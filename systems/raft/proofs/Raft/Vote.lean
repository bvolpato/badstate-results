import Raft.Inv
namespace Raft

theorem keepsVote : KeepsVote := by
  intro S _ Q s w c t i k meet inv ask le free fit
  generalize hs : ({ s with
      term := put s.term w t, voted := put s.voted w (some c),
      role := put s.role w (if t = s.term w then s.role w else .follower),
      grants := fun t' v' d => s.grants t' v' d ∨ (t' = t ∧ v' = w ∧ d = c),
      ballot := fun t' v' => if t' = t ∧ v' = w then s.log w else s.ballot t' v' } : State S) = u
  have self : u.term w = t := by subst hs; simp [put]
  have other : ∀ v, v ≠ w → u.term v = s.term v := by intro v h; subst hs; simp [put, h]
  have up : ∀ v, s.term v ≤ u.term v := by
    intro v
    by_cases e : v = w
    · subst e; omega
    · rw [other v e]; exact Nat.le_refl _
  have g : Grow s u := by
    refine ⟨up, ?_, ?_, ?_, ?_⟩ <;> subst hs
    · exact fun _ h => h
    · exact fun _ => List.prefix_refl _
    · exact fun _ _ _ h => h
    · exact fun _ _ _ h => .inl h
  have ballot : ∀ k v, ¬ (k = t ∧ v = w) → u.ballot k v = s.ballot k v := by
    intro k v h; subst hs; simp only [h, ite_false]
  have mine : u.ballot t w = s.log w := by subst hs; simp
  have grants : ∀ k v d, u.grants k v d ↔ s.grants k v d ∨ (k = t ∧ v = w ∧ d = c) := by
    intro k v d; subst hs; exact Iff.rfl
  have log : u.log = s.log := by subst hs; rfl
  have book : u.book = s.book := by subst hs; rfl
  have won : u.won = s.won := by subst hs; rfl
  have acks : u.acks = s.acks := by subst hs; rfl
  have asks : u.asks = s.asks := by subst hs; rfl
  have sent : u.sent = s.sent := by subst hs; rfl
  have commit : u.commit = s.commit := by subst hs; rfl
  have votedW : u.voted w = some c := by subst hs; simp [put]
  have voted : ∀ v, v ≠ w → u.voted v = s.voted v := by intro v h; subst hs; simp [put, h]
  have roleW : u.role w = if t = s.term w then s.role w else .follower := by subst hs; simp [put]
  have role : ∀ v, v ≠ w → u.role v = s.role v := by intro v h; subst hs; simp [put, h]
  clear hs
  -- A server that voted in this term before voted for the same candidate.
  have same : ∀ d, s.grants t w d → d = c := by
    intro d h
    have old := inv.grantTerm t w d h
    have eq : t = s.term w := Nat.le_antisymm old.1 le
    rcases free eq with no | yes
    · rw [old.2 eq] at no; cases no
    · rw [old.2 eq] at yes; exact Option.some.inj yes
  constructor
  case grantTerm =>
    intro k v d h
    rcases (grants k v d).1 h with h | ⟨rfl, rfl, rfl⟩
    · have old := inv.grantTerm k v d h
      refine ⟨Nat.le_trans old.1 (up v), fun eq => ?_⟩
      by_cases e : v = w
      · subst e; rw [self] at eq; subst eq; rw [votedW, same d h]
      · rw [voted v e]; rw [other v e] at eq; exact old.2 eq
    · exact ⟨by omega, fun _ => votedW⟩
  case grantOne =>
    intro k v d d' h h'
    rcases (grants k v d).1 h with h | ⟨rfl, rfl, rfl⟩ <;> rcases (grants _ _ d').1 h' with h' | ⟨e, e', e''⟩
    · exact inv.grantOne k v d d' h h'
    · subst e e'; rw [e'']; exact same d h
    · exact (same d' h').symm
    · exact e''.symm
  case grantAsk =>
    intro k v d h
    by_cases e : k = t ∧ v = w
    · obtain ⟨rfl, rfl⟩ := e
      have : d = c := by
        rcases (grants _ _ d).1 h with h | ⟨_, _, h⟩
        · exact same d h
        · exact h
      subst this
      rw [mine, asks]; exact ⟨i, _, ask, fit⟩
    · rcases (grants k v d).1 h with h | ⟨a, b, _⟩
      · rw [ballot k v e, asks]; exact inv.grantAsk k v d h
      · exact absurd ⟨a, b⟩ e
  case askTerm => rw [asks]; exact fun k d i j h => Nat.le_trans (inv.askTerm k d i j h) (up d)
  case askOne => rw [asks]; exact inv.askOne
  case cand =>
    intro d hd
    rw [log, won, asks]
    by_cases e : d = w
    · subst e; rw [roleW] at hd; rw [self]
      split at hd
      · next eq => rw [eq]; exact inv.cand d hd
      · cases hd
    · rw [other d e]; rw [role d e] at hd; exact inv.cand d hd
  case wonQuorum =>
    intro k d h; rw [won] at h
    obtain ⟨q, hq, hv⟩ := inv.wonQuorum k d h
    exact ⟨q, hq, fun v hm => (grants ..).2 (.inl (hv v hm))⟩
  case wonTerm =>
    intro k d h; rw [won] at h
    exact ⟨Nat.le_trans (inv.wonTerm k d h).1 (up d), (inv.wonTerm k d h).2⟩
  case bookNone => rw [won, book]; exact inv.bookNone
  case lead =>
    intro d hd
    rw [log, won, book]
    by_cases e : d = w
    · subst e; rw [roleW] at hd; rw [self]
      split at hd
      · next eq => rw [eq]; exact inv.lead d hd
      · cases hd
    · rw [other d e]; rw [role d e] at hd; exact inv.lead d hd
  case goodLog => rw [log]; exact fun v => g.good (inv.goodLog v)
  case goodBallot =>
    intro k v
    by_cases e : k = t ∧ v = w
    · obtain ⟨rfl, rfl⟩ := e; rw [mine]; exact g.good (inv.goodLog _)
    · rw [ballot k v e]; exact g.good (inv.goodBallot k v)
  case goodBook => rw [book]; exact fun k => g.good (inv.goodBook k)
  case monoLog => rw [log]; exact inv.monoLog
  case monoBallot =>
    intro k v
    by_cases e : k = t ∧ v = w
    · obtain ⟨rfl, rfl⟩ := e; rw [mine]; exact inv.monoLog _
    · rw [ballot k v e]; exact inv.monoBallot k v
  case monoBook => rw [book]; exact inv.monoBook
  case late =>
    intro d i hd lt
    rw [log] at lt
    have same : u.term d = s.term d ∧ s.role d = .candidate := by
      by_cases e : d = w
      · subst e; rw [roleW] at hd; rw [self]
        split at hd
        · next eq => exact ⟨eq, hd⟩
        · cases hd
      · rw [role d e] at hd; exact ⟨other d e, hd⟩
    rw [same.1] at lt ⊢
    obtain ⟨q, hq, hv⟩ := inv.late d i same.2 lt
    refine ⟨q, hq, fun x hx => ⟨Nat.lt_of_lt_of_le (hv x hx).1 (up x), fun h => ?_⟩⟩
    rcases (grants _ x d).1 h with h | ⟨a, rfl, _⟩
    · exact (hv x hx).2 h
    · have := (hv x hx).1; omega
  case termBook => rw [book]; exact inv.termBook
  case sent =>
    rw [sent, won, book]
    intro k p j es m h
    obtain ⟨a, b, c, d, e⟩ := inv.sent k p j es m h
    exact ⟨a, b, c, d, g.safe (Nat.le_refl _) e⟩
  case ack =>
    rw [acks, won, book]
    intro k v n h
    obtain ⟨a, b, c⟩ := inv.ack k v n h
    exact ⟨Nat.le_trans a (up v), b, c⟩
  case keepLog =>
    rw [acks, book, log]
    exact fun k v n m h hm own => g.has (inv.place h hm) (inv.keepLog k v n m h hm own)
  case keepBallot =>
    rw [acks, book]
    intro k k' v d n m hg lt h hm own
    by_cases e : k' = t ∧ v = w
    · obtain ⟨rfl, rfl⟩ := e
      rw [mine]; exact g.has (inv.place h hm) (inv.keepLog k _ n m h hm own)
    · rw [ballot k' v e]
      rcases (grants k' v d).1 hg with hg | ⟨a, b, _⟩
      · exact g.has (inv.place h hm) (inv.keepBallot k k' v d n m hg lt h hm own)
      · exact absurd ⟨a, b⟩ e
  case keepBook =>
    rw [won, book]
    exact fun k k' m hk hk' lt len own => g.has len (inv.keepBook k k' m hk hk' lt len own)
  case commit => rw [commit, log]; exact fun v => g.safe (up v) (inv.commit v)

end Raft
