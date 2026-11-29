import Raft.Inv
namespace Raft

theorem keepsWin : KeepsWin := by
  intro S _ Q s c q meet inv cand quorum votes
  obtain ⟨ask, notMe, pos⟩ := inv.cand c cand
  -- Nobody else won this term: two quorums share a voter, and the voter voted once.
  have none : s.won (s.term c) = none := by
    cases h : s.won (s.term c) with
    | none => rfl
    | some d =>
      obtain ⟨q', hq', votes'⟩ := inv.wonQuorum _ d h
      obtain ⟨v, a, b⟩ := meet.1 q q' quorum hq'
      have := inv.grantOne _ v c d (votes v a) (votes' v b)
      subst this; exact absurd h notMe
  have empty := inv.bookNone _ none
  -- The log of the candidate has no entry of its own term.
  have before : ∀ i, termAt (s.log c) i ≠ s.term c := by
    intro i h
    cases i with
    | zero => simp only [termAt] at h; omega
    | succ i =>
      by_cases len : i < (s.log c).length
      · have := (inv.goodLog c i len).2
        rw [h] at this; exact this none
      · rw [termAt_big _ _ (by omega)] at h; omega
  -- A quorum of a later term would share a voter with the quorum of this one, so the log has no later entry.
  have bound : ∀ i, termAt (s.log c) i ≤ s.term c := by
    intro i
    apply Classical.byContradiction
    intro far
    obtain ⟨q', hq', hv⟩ := inv.late c i cand (by omega)
    obtain ⟨v, a, b⟩ := meet.1 q q' quorum hq'
    exact (hv v b).2 (votes v a)
  generalize hs : ({ s with
      role := put s.role c .leader, won := put s.won (s.term c) (some c), book := put s.book (s.term c) (s.log c) } : State S) = u
  have wonT : u.won (s.term c) = some c := by subst hs; simp [put]
  have won : ∀ k, k ≠ s.term c → u.won k = s.won k := by intro k h; subst hs; simp [put, h]
  have bookT : u.book (s.term c) = s.log c := by subst hs; simp [put]
  have book : ∀ k, k ≠ s.term c → u.book k = s.book k := by intro k h; subst hs; simp [put, h]
  have role : ∀ d, d ≠ c → u.role d = s.role d := by intro d h; subst hs; simp [put, h]
  have roleC : u.role c = .leader := by subst hs; simp [put]
  have term : u.term = s.term := by subst hs; rfl
  have log : u.log = s.log := by subst hs; rfl
  have g : Grow s u := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [term]; exact fun _ => Nat.le_refl _
    · intro k h; by_cases e : k = s.term c
      · rw [e, wonT]; simp
      · rw [won k e]; exact h
    · intro k; by_cases e : k = s.term c
      · rw [e, bookT, empty]; exact List.nil_prefix
      · rw [book k e]; exact List.prefix_refl _
    · subst hs; exact fun _ _ _ h => h
    · subst hs; exact fun _ _ _ h => .inl h
  have acks : u.acks = s.acks := by subst hs; rfl
  have asks : u.asks = s.asks := by subst hs; rfl
  have grants : u.grants = s.grants := by subst hs; rfl
  have ballot : u.ballot = s.ballot := by subst hs; rfl
  have voted : u.voted = s.voted := by subst hs; rfl
  have sent : u.sent = s.sent := by subst hs; rfl
  have commit : u.commit = s.commit := by subst hs; rfl
  clear hs
  have old : ∀ k, s.won k ≠ Option.none → k ≠ s.term c := fun k h e => h (e ▸ none)
  constructor
  case grantTerm => rw [grants, term, voted]; exact inv.grantTerm
  case grantOne => rw [grants]; exact inv.grantOne
  case grantAsk => rw [grants, asks, ballot]; exact inv.grantAsk
  case askTerm => rw [asks, term]; exact inv.askTerm
  case askOne => rw [asks]; exact inv.askOne
  case cand =>
    intro d hd
    rw [asks, term, log]
    by_cases e : d = c
    · subst e; rw [roleC] at hd; cases hd
    · rw [role d e] at hd
      obtain ⟨a, b, l⟩ := inv.cand d hd
      refine ⟨a, ?_, l⟩
      by_cases eq : s.term d = s.term c
      · rw [eq, wonT]; intro h; exact e (Option.some.inj h).symm
      · rw [won _ eq]; exact b
  case wonQuorum =>
    intro k d h; rw [grants]
    by_cases e : k = s.term c
    · subst e; rw [wonT] at h; have := Option.some.inj h; subst this; exact ⟨q, quorum, votes⟩
    · rw [won k e] at h; exact inv.wonQuorum k d h
  case wonTerm =>
    intro k d h; rw [term]
    by_cases e : k = s.term c
    · subst e; rw [wonT] at h; have := Option.some.inj h; subst this; exact ⟨Nat.le_refl _, pos⟩
    · rw [won k e] at h; exact inv.wonTerm k d h
  case bookNone =>
    intro k h
    by_cases e : k = s.term c
    · subst e; rw [wonT] at h; cases h
    · rw [won k e] at h; rw [book k e]; exact inv.bookNone k h
  case lead =>
    intro d hd
    rw [term, log]
    by_cases e : d = c
    · subst e; exact ⟨wonT, bookT.symm⟩
    · rw [role d e] at hd
      obtain ⟨a, b⟩ := inv.lead d hd
      have ne := old (s.term d) (by rw [a]; simp)
      rw [won _ ne, book _ ne]; exact ⟨a, b⟩
  case goodLog => rw [log]; exact fun v => g.good (inv.goodLog v)
  case goodBallot => rw [ballot]; exact fun k v => g.good (inv.goodBallot k v)
  case goodBook =>
    intro k
    by_cases e : k = s.term c
    · subst e; rw [bookT]; exact g.good (inv.goodLog c)
    · rw [book k e]; exact g.good (inv.goodBook k)
  case monoLog => rw [log]; exact inv.monoLog
  case monoBallot => rw [ballot]; exact inv.monoBallot
  case monoBook =>
    intro k
    by_cases e : k = s.term c
    · subst e; rw [bookT]; exact inv.monoLog c
    · rw [book k e]; exact inv.monoBook k
  case late =>
    intro d i hd lt
    rw [term, log] at lt
    rw [grants, term]
    by_cases e : d = c
    · subst e; rw [roleC] at hd; cases hd
    · rw [role d e] at hd; exact inv.late d i hd lt
  case termBook =>
    intro k i
    by_cases e : k = s.term c
    · subst e; rw [bookT]; exact bound i
    · rw [book k e]; exact inv.termBook k i
  case sent =>
    rw [sent]
    intro k p j es m h
    obtain ⟨a, b, c', d, e⟩ := inv.sent k p j es m h
    rw [book k (old k a)]
    exact ⟨g.won k a, b, c', d, g.safe (Nat.le_refl _) e⟩
  case ack =>
    rw [acks, term]
    intro k v n h
    obtain ⟨a, b, c'⟩ := inv.ack k v n h
    rw [book k (old k c')]
    exact ⟨a, b, g.won k c'⟩
  case keepLog =>
    rw [acks, log]
    intro k v n m h hm own
    rw [book k (old k (inv.ack k v n h).2.2)] at own
    exact g.has (inv.place h hm) (inv.keepLog k v n m h hm own)
  case keepBallot =>
    rw [acks, grants, ballot]
    intro k k' v d n m hg lt h hm own
    rw [book k (old k (inv.ack k v n h).2.2)] at own
    exact g.has (inv.place h hm) (inv.keepBallot k k' v d n m hg lt h hm own)
  case keepBook =>
    intro k k' m hk hk' lt len own
    by_cases e : k = s.term c
    · subst e; rw [bookT] at own; exact absurd own (before m)
    rw [won k e] at hk
    rw [book k e] at len own
    apply g.has len
    by_cases e' : k' = s.term c
    · subst e'; rw [bookT]
      -- The heart of the proof: a new leader has what can be committed in an earlier term.
      by_cases acked : ∀ v, q v → ∀ n, s.acks k v n → n < m
      · refine .inl ⟨q, quorum, fun v hv => ⟨?_, acked v hv⟩⟩
        have := (inv.grantTerm _ v c (votes v hv)).1; omega
      · simp only [Classical.not_forall] at acked
        obtain ⟨v, hv, n, hn, hm⟩ := acked
        rcases inv.keepBallot k _ v c n m (votes v hv) lt hn (by omega) own with dead | has
        · exact .inl dead
        obtain ⟨i, j, ask', fit⟩ := inv.grantAsk _ v c (votes v hv)
        obtain ⟨rfl, rfl⟩ := inv.askOne _ c _ _ _ _ ask' ask
        have kpos : 1 ≤ k := by
          cases h : s.won k with
          | none => exact absurd h hk
          | some d => exact (inv.wonTerm k d h).2
        have mpos : 0 < m := by
          cases m with
          | zero => simp only [termAt] at own; omega
          | succ m => omega
        have plen : ((s.book k).take m).length = m := by simp only [List.length_take]; omega
        have vlen : m ≤ (s.ballot (s.term c) v).length := by have := has.length_le; omega
        have vterm : k ≤ lastTerm (s.ballot (s.term c) v) := by
          have a := termAt_prefix has m (by omega)
          rw [termAt_take _ _ _ (Nat.le_refl _), own] at a
          rw [a]; exact inv.monoBallot _ v m _ vlen (Nat.le_refl _)
        have ballotGood := ((inv.goodBallot (s.term c) v).whole (by omega)).1
        rcases fit with later | ⟨equal, long⟩
        · -- The candidate has an entry of a later term, whose leader had the entries.
          have lpos : 0 < (s.log c).length := by
            rcases Nat.eq_zero_or_pos (s.log c).length with z | p
            · simp only [lastTerm, z, termAt] at later; omega
            · exact p
          obtain ⟨logGood, wonE⟩ := (inv.goodLog c).whole lpos
          have le := bound (s.log c).length
          have ne := before (s.log c).length
          simp only [lastTerm] at *
          rcases inv.keepBook k _ m hk wonE (by omega) len own with dead | has'
          · exact .inl dead
          right
          apply List.prefix_of_prefix_length_le has' logGood
          rw [plen]
          apply Classical.byContradiction
          intro short
          have p := List.prefix_of_prefix_length_le logGood has' (by omega)
          have a := termAt_prefix p (s.log c).length (Nat.le_refl _)
          rw [termAt_take _ _ _ (by omega)] at a
          have b := inv.monoBook k (s.log c).length m (by omega) len
          omega
        · -- The last entries have one term, so the shorter log is a part of the longer one.
          have logGood := ((inv.goodLog c).whole (by omega)).1
          rw [← equal] at logGood
          exact .inr (has.trans (List.prefix_of_prefix_length_le ballotGood logGood long))
    · rw [book k' e']; rw [won k' e'] at hk'; exact inv.keepBook k k' m hk hk' lt len own
  case commit => rw [commit, log, term]; exact fun v => g.safe (Nat.le_refl _) (inv.commit v)

end Raft
