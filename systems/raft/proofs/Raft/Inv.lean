import Raft.Spec
/-! The invariant of the proof, and what each group of steps must show about it. -/
namespace Raft

set_option linter.unusedSectionVars false

variable {S : Type} [DecidableEq S]

/-- `m` entries of the book of term `t` can never be committed: an election quorum is in later terms, and
no member acknowledged so many entries in term `t`. -/
def Dead (Q : Quorums S) (s : State S) (t m : Nat) : Prop :=
  ∃ q, Q.elect q ∧ ∀ v, q v → t < s.term v ∧ ∀ n, s.acks t v n → n < m

/-- Each entry brings the book of its term with it, up to its own place. -/
def Good (s : State S) (l : Log) : Prop :=
  ∀ i, i < l.length → l.take (i + 1) <+: s.book (termAt l (i + 1)) ∧ s.won (termAt l (i + 1)) ≠ none

def Mono (l : Log) : Prop := ∀ i j, i ≤ j → j ≤ l.length → termAt l i ≤ termAt l j

/-- The log `l` has the first `m` entries of the book of term `t`, or they can never be committed. -/
def Has (Q : Quorums S) (s : State S) (t m : Nat) (l : Log) : Prop :=
  Dead Q s t m ∨ (s.book t).take m <+: l

/-- The first `n` entries of the log `l` are committed by a leader of term `u` or before. -/
def Safe (Q : Quorums S) (s : State S) (u n : Nat) (l : Log) : Prop :=
  n ≤ l.length ∧ (n = 0 ∨ ∃ t m, t ≤ u ∧ s.won t ≠ none ∧ Stored Q ownTerm s t m ∧ l.take n <+: (s.book t).take m)

structure Inv (Q : Quorums S) (s : State S) : Prop where
  grantTerm : ∀ t v c, s.grants t v c → t ≤ s.term v ∧ (t = s.term v → s.voted v = some c)
  grantOne : ∀ t v c d, s.grants t v c → s.grants t v d → c = d
  grantAsk : ∀ t v c, s.grants t v c → ∃ i k, s.asks t c i k ∧ upToDate i k (s.ballot t v)
  askTerm : ∀ t c i k, s.asks t c i k → t ≤ s.term c
  askOne : ∀ t c i k i' k', s.asks t c i k → s.asks t c i' k' → i = i' ∧ k = k'
  cand : ∀ c, s.role c = .candidate →
    s.asks (s.term c) c (s.log c).length (lastTerm (s.log c)) ∧ s.won (s.term c) ≠ some c ∧ 1 ≤ s.term c
  wonQuorum : ∀ t c, s.won t = some c → ∃ q, Q.elect q ∧ ∀ v, q v → s.grants t v c
  wonTerm : ∀ t c, s.won t = some c → t ≤ s.term c ∧ 1 ≤ t
  bookNone : ∀ t, s.won t = none → s.book t = []
  lead : ∀ c, s.role c = .leader → s.won (s.term c) = some c ∧ s.log c = s.book (s.term c)
  goodLog : ∀ v, Good s (s.log v)
  goodBallot : ∀ t v, Good s (s.ballot t v)
  goodBook : ∀ t, Good s (s.book t)
  monoLog : ∀ v, Mono (s.log v)
  monoBallot : ∀ t v, Mono (s.ballot t v)
  monoBook : ∀ t, Mono (s.book t)
  late : ∀ c i, s.role c = .candidate → s.term c < termAt (s.log c) i →
    ∃ q, Q.elect q ∧ ∀ v, q v → s.term c < s.term v ∧ ¬ s.grants (s.term c) v c
  termBook : ∀ t i, termAt (s.book t) i ≤ t
  sent : ∀ t p k es m, s.sent t p k es m → s.won t ≠ none ∧ p + es.length ≤ (s.book t).length ∧
    k = termAt (s.book t) p ∧ (s.book t).take (p + es.length) = (s.book t).take p ++ es ∧ Safe Q s t m (s.book t)
  ack : ∀ t v n, s.acks t v n → t ≤ s.term v ∧ n ≤ (s.book t).length ∧ s.won t ≠ none
  keepLog : ∀ t v n m, s.acks t v n → m ≤ n → termAt (s.book t) m = t → Has Q s t m (s.log v)
  keepBallot : ∀ t t' v c n m, s.grants t' v c → t < t' → s.acks t v n → m ≤ n → termAt (s.book t) m = t →
    Has Q s t m (s.ballot t' v)
  keepBook : ∀ t t' m, s.won t ≠ none → s.won t' ≠ none → t < t' → m ≤ (s.book t).length →
    termAt (s.book t) m = t → Has Q s t m (s.book t')
  commit : ∀ v, Safe Q s (s.term v) (s.commit v) (s.log v)

/-! What the steps must show. Each one is an obligation of its own. -/

/-- The statement that all steps together prove. -/
def Invariant : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S), Q.meet → Reach Q ownTerm s → Inv Q s

def KeepsTimeout : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S) (c : S), Q.meet → Inv Q s →
    Inv Q { s with
      term := put s.term c (s.term c + 1), voted := put s.voted c (some c), role := put s.role c .candidate,
      asks := fun t d i k => s.asks t d i k ∨
        (t = s.term c + 1 ∧ d = c ∧ i = (s.log c).length ∧ k = lastTerm (s.log c)),
      grants := fun t v d => s.grants t v d ∨ (t = s.term c + 1 ∧ v = c ∧ d = c),
      ballot := fun t v => if t = s.term c + 1 ∧ v = c then s.log c else s.ballot t v }

def KeepsVote : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S) (v c : S) (t i k : Nat), Q.meet → Inv Q s →
    s.asks t c i k → s.term v ≤ t → (t = s.term v → s.voted v = none ∨ s.voted v = some c) → upToDate i k (s.log v) →
    Inv Q { s with
      term := put s.term v t, voted := put s.voted v (some c),
      role := put s.role v (if t = s.term v then s.role v else .follower),
      grants := fun t' v' d => s.grants t' v' d ∨ (t' = t ∧ v' = v ∧ d = c),
      ballot := fun t' v' => if t' = t ∧ v' = v then s.log v else s.ballot t' v' }

def KeepsWin : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S) (c : S) (q : S → Prop), Q.meet → Inv Q s →
    s.role c = .candidate → Q.elect q → (∀ v, q v → s.grants (s.term c) v c) →
    Inv Q { s with
      role := put s.role c .leader, won := put s.won (s.term c) (some c), book := put s.book (s.term c) (s.log c) }

def KeepsPropose : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S) (c : S) (x : Nat), Q.meet → Inv Q s →
    s.role c = .leader →
    Inv Q { s with
      log := put s.log c (s.log c ++ [⟨s.term c, x⟩]), book := put s.book (s.term c) (s.log c ++ [⟨s.term c, x⟩]) }

def KeepsSend : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S) (c : S) (p n : Nat), Q.meet → Inv Q s →
    s.role c = .leader → p ≤ (s.log c).length →
    Inv Q { s with
      sent := fun t p' k es m => s.sent t p' k es m ∨
        (t = s.term c ∧ p' = p ∧ k = termAt (s.log c) p ∧ es = ((s.log c).drop p).take n ∧ m = s.commit c) }

def KeepsAccept : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S) (v : S) (t p k m : Nat) (all es : List Entry) (l : Log),
    Q.meet → Inv Q s → s.sent t p k all m → es <+: all → s.term v ≤ t → p ≤ (s.log v).length → termAt (s.log v) p = k →
    Merged (s.log v) ((s.log v).take p ++ es) l →
    Inv Q { s with
      term := put s.term v t, voted := put s.voted v (if t = s.term v then s.voted v else none),
      role := put s.role v .follower, log := put s.log v l,
      commit := put s.commit v (max (s.commit v) (min m (p + es.length))),
      acks := fun t' v' n => s.acks t' v' n ∨ (t' = t ∧ v' = v ∧ n = p + es.length) }

def KeepsCut : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S) (v : S) (t p k m d e : Nat) (es : List Entry),
    Q.meet → Inv Q s → s.sent t p k es m → s.term v ≤ t → p ≤ (s.log v).length → termAt (s.log v) p = k →
    d < (s.log v).length → e ≤ d → e < p + es.length →
    termAt (s.log v) (e + 1) ≠ termAt ((s.log v).take p ++ es) (e + 1) →
    Inv Q { s with
      term := put s.term v t, voted := put s.voted v (if t = s.term v then s.voted v else none),
      role := put s.role v .follower, log := put s.log v ((s.log v).take d) }

def KeepsEarly : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S) (v : S) (t p k m n : Nat) (es : List Entry) (l : Log),
    Q.meet → Inv Q s → s.sent t p k es m → s.term v ≤ t → p ≤ (s.log v).length → termAt (s.log v) p = k →
    Partly (s.log v) p es l → n ≤ s.commit v →
    Inv Q { s with role := put s.role v .follower, log := put s.log v l, commit := put s.commit v n }

def KeepsSelf : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S) (c : S), Q.meet → Inv Q s → s.role c = .leader →
    Inv Q { s with
      acks := fun t v n => s.acks t v n ∨ (t = s.term c ∧ v = c ∧ n = (s.log c).length) }

def KeepsAdvance : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S) (c : S) (m : Nat), Q.meet → Inv Q s →
    s.role c = .leader → s.commit c ≤ m → Enough Q ownTerm s (s.log c) (s.term c) m →
    Inv Q { s with commit := put s.commit c m }

def KeepsNewTerm : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S) (v : S) (t : Nat), Q.meet → Inv Q s → s.term v < t →
    Inv Q { s with
      term := put s.term v t, voted := put s.voted v none, role := put s.role v .follower }

def KeepsRestart : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S) (v : S) (n : Nat), Q.meet → Inv Q s → n ≤ s.commit v →
    Inv Q { s with role := put s.role v .follower, commit := put s.commit v n }

/-- `Merged` for whole entries. -/
inductive Joined (old new : Log) : Log → Prop
  | keep : new <+: old → Joined old new old
  | replace : ¬ new <+: old → Joined old new new

/-! Facts about lists. -/

theorem Agrees.length {a b : Log} (h : Agrees a b) : a.length ≤ b.length := by
  have := h.length_le; simpa using this

theorem Agrees.termAt {a b : Log} (h : Agrees a b) (i : Nat) (hi : i ≤ a.length) :
    Raft.termAt a i = Raft.termAt b i := by
  cases i with
  | zero => rfl
  | succ i =>
    obtain ⟨c, hc⟩ := h
    have e : (a.map Entry.term)[i]? = (b.map Entry.term)[i]? := by
      rw [← hc, List.getElem?_append_left (by simp only [List.length_map]; omega)]
    simp only [List.getElem?_map] at e
    simp only [Raft.termAt, e]

theorem termAt_take (l : Log) (n i : Nat) (h : i ≤ n) : termAt (l.take n) i = termAt l i := by
  cases i with
  | zero => rfl
  | succ i => simp [termAt, List.getElem?_take, show i < n by omega]

theorem termAt_prefix {a b : Log} (h : a <+: b) (i : Nat) (hi : i ≤ a.length) : termAt a i = termAt b i := by
  obtain ⟨c, rfl⟩ := h
  cases i with
  | zero => rfl
  | succ i => simp [termAt, List.getElem?_append_left (show i < a.length by omega)]

theorem termAt_big (l : Log) (i : Nat) (h : l.length < i) : termAt l i = 0 := by
  cases i with
  | zero => omega
  | succ i => simp [termAt, List.getElem?_eq_none (show l.length ≤ i by omega)]

theorem prefix_take {a b : Log} (h : a <+: b) (n : Nat) (hn : a.length ≤ n) : a <+: b.take n := by
  rw [List.prefix_take_iff]; exact ⟨h, hn⟩

theorem take_of_prefix {a b : Log} (h : a <+: b) : b.take a.length = a := by
  obtain ⟨c, rfl⟩ := h; simp

/-! What every step leaves in place. -/

/-- The later state knows at least as much, and a new acknowledgement is not for an old term. -/
structure Grow (s t : State S) : Prop where
  term : ∀ v, s.term v ≤ t.term v
  won : ∀ k, s.won k ≠ none → t.won k ≠ none
  book : ∀ k, s.book k <+: t.book k
  acks : ∀ k v n, s.acks k v n → t.acks k v n
  fresh : ∀ k v n, t.acks k v n → s.acks k v n ∨ s.term v ≤ k

variable {Q : Quorums S} {s t : State S}

theorem Grow.dead (g : Grow s t) {k m : Nat} (h : Dead Q s k m) : Dead Q t k m := by
  obtain ⟨q, hq, hv⟩ := h
  refine ⟨q, hq, fun v hm => ⟨Nat.lt_of_lt_of_le (hv v hm).1 (g.term v), fun n hn => ?_⟩⟩
  rcases g.fresh k v n hn with old | new
  · exact (hv v hm).2 n old
  · have := (hv v hm).1; omega

theorem Grow.take (g : Grow s t) {k m : Nat} (h : m ≤ (s.book k).length) : (t.book k).take m = (s.book k).take m := by
  obtain ⟨c, hc⟩ := g.book k
  rw [← hc, List.take_append_of_le_length h]

theorem Grow.termAt (g : Grow s t) {k m : Nat} (h : m ≤ (s.book k).length) :
    Raft.termAt (t.book k) m = Raft.termAt (s.book k) m :=
  (termAt_prefix (g.book k) m h).symm

theorem Grow.stored (g : Grow s t) {k m : Nat} (h : Stored Q ownTerm s k m) : Stored Q ownTerm t k m := by
  obtain ⟨own, pos, len, q, hq, hv⟩ := h
  refine ⟨?_, pos, Nat.le_trans len (g.book k).length_le, q, hq, fun v hm => ?_⟩
  · rw [ownTerm, g.termAt len]; exact own
  · obtain ⟨n, hn, ha⟩ := hv v hm
    exact ⟨n, hn, g.acks k v n ha⟩

theorem Grow.good (g : Grow s t) {l : Log} (h : Good s l) : Good t l :=
  fun i hi => ⟨(h i hi).1.trans (g.book _), g.won _ (h i hi).2⟩

theorem Grow.has (g : Grow s t) {k m : Nat} {l : Log} (len : m ≤ (s.book k).length) (h : Has Q s k m l) :
    Has Q t k m l := by
  rcases h with d | p
  · exact .inl (g.dead d)
  · right; rw [g.take len]; exact p

theorem Grow.safe (g : Grow s t) {u u' n : Nat} {l : Log} (hu : u ≤ u') (h : Safe Q s u n l) : Safe Q t u' n l := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with z | ⟨k, m, hk, hw, hs, hp⟩
  · exact .inl z
  · refine .inr ⟨k, m, by omega, g.won k hw, g.stored hs, ?_⟩
    rw [g.take hs.2.2.1]; exact hp

/-- What is committed is not dead. -/
theorem Stored.alive (meet : Q.meet) {k m : Nat} (h : Stored Q ownTerm s k m) : ¬ Dead Q s k m := by
  obtain ⟨_, _, _, q, hq, hv⟩ := h
  rintro ⟨p, hp, hd⟩
  obtain ⟨v, vp, vq⟩ := meet.2 p q hp hq
  obtain ⟨n, hn, ha⟩ := hv v vq
  have := (hd v vp).2 n ha
  omega

/-- An acknowledgement of a place after the end of a book cannot exist, so its book has the place. -/
theorem Inv.place (inv : Inv Q s) {k m : Nat} {v : S} {n : Nat} (h : s.acks k v n) (hm : m ≤ n) :
    m ≤ (s.book k).length := Nat.le_trans hm (inv.ack k v n h).2.1

/-- A log with the first entries of a book, all of them committed, keeps them in each later book. -/
theorem Inv.later (inv : Inv Q s) (meet : Q.meet) {k m u : Nat} (hs : Stored Q ownTerm s k m)
    (hk : s.won k ≠ none) (hu : s.won u ≠ none) (le : k ≤ u) : (s.book k).take m <+: s.book u := by
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · rcases inv.keepBook k u m hk hu lt hs.2.2.1 hs.1 with d | p
    · exact absurd d (hs.alive meet)
    · exact p
  · subst eq; exact List.take_prefix _ _

/-! Parts and extensions of a log. -/

theorem Good.whole {l : Log} (h : Good s l) (pos : 0 < l.length) :
    l <+: s.book (lastTerm l) ∧ s.won (lastTerm l) ≠ none := by
  have := h (l.length - 1) (by omega)
  rw [show l.length - 1 + 1 = l.length by omega, List.take_length] at this
  exact this

theorem Good.take {l : Log} (h : Good s l) (n : Nat) : Good s (l.take n) := by
  intro i hi
  simp only [List.length_take] at hi
  rw [List.take_take, show min (i + 1) n = i + 1 by omega, termAt_take l n (i + 1) (by omega)]
  exact h i (by omega)

theorem Mono.take {l : Log} (h : Mono l) (n : Nat) : Mono (l.take n) := by
  intro i j le hj
  simp only [List.length_take] at hj
  rw [termAt_take l n i (by omega), termAt_take l n j (by omega)]
  exact h i j le (by omega)

theorem Has.more {k m : Nat} {l l' : Log} (h : Has Q s k m l) (p : l <+: l') : Has Q s k m l' :=
  h.imp id fun a => a.trans p

theorem Safe.more {u n : Nat} {l l' : Log} (h : Safe Q s u n l) (p : l <+: l') : Safe Q s u n l' := by
  obtain ⟨c, rfl⟩ := p
  refine ⟨by have := h.1; simp only [List.length_append]; omega, ?_⟩
  rw [List.take_append_of_le_length h.1]
  exact h.2

theorem Safe.less {u n n' : Nat} {l : Log} (h : Safe Q s u n l) (le : n' ≤ n) : Safe Q s u n' l := by
  refine ⟨Nat.le_trans le h.1, ?_⟩
  rcases h.2 with z | ⟨k, m, hk, hw, hs, hp⟩
  · left; omega
  · refine .inr ⟨k, m, hk, hw, hs, List.IsPrefix.trans ?_ hp⟩
    exact List.prefix_of_prefix_length_le (List.take_prefix _ _) (List.take_prefix _ _)
      (by simp only [List.length_take]; omega)

theorem same_prefix {a b c : Log} (ha : a <+: c) (hb : b <+: c) (h : a.length = b.length) : a = b :=
  (List.prefix_of_prefix_length_le ha hb (by omega)).eq_of_length h

end Raft
