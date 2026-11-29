import Raft.Inv
namespace Raft

theorem keepsCut : KeepsCut := by
  intro S _ Q s v t p k m d e es meet inv msg le len fits inLog eLe inNew differ
  obtain ⟨wonT, long, kEq, parts, safe⟩ := inv.sent t p k es m msg
  -- The entry before the new ones agrees, so everything before it agrees.
  have head : (s.log v).take p = (s.book t).take p := by
    rcases Nat.eq_zero_or_pos p with z | pos
    · subst z; simp
    · have a := (inv.goodLog v (p - 1) (by omega)).1
      have b := (inv.goodBook t (p - 1) (by omega)).1
      rw [show p - 1 + 1 = p by omega] at a b
      rw [fits, kEq] at a
      exact same_prefix a b (by simp only [List.length_take]; omega)
  have differ : termAt (s.log v) (e + 1) ≠ termAt (s.book t) (e + 1) := by
    rw [head, ← parts, termAt_take _ _ _ (by omega)] at differ; exact differ
  -- What the old log and the book of the leader have in common ends before the place of the difference, so the cut keeps it.
  have stays : ∀ P : Log, P <+: s.log v → P <+: s.book t → P <+: (s.log v).take d := by
    intro P a b
    apply prefix_take a
    apply Classical.byContradiction
    intro big
    exact differ ((termAt_prefix a (e + 1) (by omega)).symm.trans (termAt_prefix b (e + 1) (by omega)))
  generalize hl : (s.log v).take d = l at *
  have good : Good s l := by rw [← hl]; exact (inv.goodLog v).take d
  have mono : Mono l := by rw [← hl]; exact (inv.monoLog v).take d
  generalize hs : ({ s with
      term := put s.term v t, voted := put s.voted v (if t = s.term v then s.voted v else none),
      role := put s.role v .follower, log := put s.log v l } : State S) = u
  have self : u.term v = t := by subst hs; simp [put]
  have other : ∀ w, w ≠ v → u.term w = s.term w := by intro w h; subst hs; simp [put, h]
  have up : ∀ w, s.term w ≤ u.term w := by
    intro w; by_cases e : w = v
    · subst e; omega
    · rw [other w e]; exact Nat.le_refl _
  have logV : u.log v = l := by subst hs; simp [put]
  have log : ∀ w, w ≠ v → u.log w = s.log w := by intro w h; subst hs; simp [put, h]
  have commit : u.commit = s.commit := by subst hs; rfl
  have votedV : u.voted v = if t = s.term v then s.voted v else none := by subst hs; simp [put]
  have voted : ∀ w, w ≠ v → u.voted w = s.voted w := by intro w h; subst hs; simp [put, h]
  have roleV : u.role v = .follower := by subst hs; simp [put]
  have role : ∀ w, w ≠ v → u.role w = s.role w := by intro w h; subst hs; simp [put, h]
  have acks : u.acks = s.acks := by subst hs; rfl
  have book : u.book = s.book := by subst hs; rfl
  have won : u.won = s.won := by subst hs; rfl
  have asks : u.asks = s.asks := by subst hs; rfl
  have grants : u.grants = s.grants := by subst hs; rfl
  have ballot : u.ballot = s.ballot := by subst hs; rfl
  have sent : u.sent = s.sent := by subst hs; rfl
  clear hs
  have g : Grow s u := by
    refine ⟨up, by rw [won]; exact fun _ h => h, by rw [book]; exact fun _ => List.prefix_refl _, ?_, ?_⟩
    · rw [acks]; exact fun _ _ _ h => h
    · rw [acks]; exact fun _ _ _ h => .inl h
  constructor
  case grantTerm =>
    rw [grants]
    intro j w d h
    have old := inv.grantTerm j w d h
    refine ⟨Nat.le_trans old.1 (up w), fun eq => ?_⟩
    by_cases e : w = v
    · subst e; rw [self] at eq; subst eq
      have : j = s.term w := Nat.le_antisymm old.1 le
      rw [votedV, ite_eq_left this]; exact old.2 this
    · rw [voted w e]; rw [other w e] at eq; exact old.2 eq
  case grantOne => rw [grants]; exact inv.grantOne
  case grantAsk => rw [grants, asks, ballot]; exact inv.grantAsk
  case askTerm => rw [asks]; exact fun j d i i' h => Nat.le_trans (inv.askTerm j d i i' h) (up d)
  case askOne => rw [asks]; exact inv.askOne
  case cand =>
    intro d hd
    by_cases e : d = v
    · subst e; rw [roleV] at hd; cases hd
    · rw [role d e] at hd; rw [asks, won, other d e, log d e]; exact inv.cand d hd
  case wonQuorum => rw [won, grants]; exact inv.wonQuorum
  case wonTerm =>
    rw [won]
    exact fun j d h => ⟨Nat.le_trans (inv.wonTerm j d h).1 (up d), (inv.wonTerm j d h).2⟩
  case bookNone => rw [won, book]; exact inv.bookNone
  case lead =>
    intro d hd
    by_cases e : d = v
    · subst e; rw [roleV] at hd; cases hd
    · rw [role d e] at hd; rw [won, book, other d e, log d e]; exact inv.lead d hd
  case goodLog =>
    intro w; by_cases e : w = v
    · rw [e, logV]; exact g.good good
    · rw [log w e]; exact g.good (inv.goodLog w)
  case goodBallot => rw [ballot]; exact fun j w => g.good (inv.goodBallot j w)
  case goodBook => rw [book]; exact fun j => g.good (inv.goodBook j)
  case monoLog =>
    intro w; by_cases e : w = v
    · rw [e, logV]; exact mono
    · rw [log w e]; exact inv.monoLog w
  case monoBallot => rw [ballot]; exact inv.monoBallot
  case monoBook => rw [book]; exact inv.monoBook
  case late =>
    intro d i hd lt
    by_cases e : d = v
    · subst e; rw [roleV] at hd; cases hd
    · rw [role d e] at hd; rw [log d e, other d e] at lt; rw [grants, other d e]
      obtain ⟨q, hq, hv⟩ := inv.late d i hd lt
      exact ⟨q, hq, fun w hw => ⟨Nat.lt_of_lt_of_le (hv w hw).1 (up w), (hv w hw).2⟩⟩
  case termBook => rw [book]; exact inv.termBook
  case sent =>
    rw [sent, won, book]
    intro j p' i es' n h
    obtain ⟨a, b, c, d, e⟩ := inv.sent j p' i es' n h
    exact ⟨a, b, c, d, g.safe (Nat.le_refl _) e⟩
  case ack =>
    rw [won, book, acks]
    intro j w n h
    obtain ⟨a, b, c⟩ := inv.ack j w n h
    exact ⟨Nat.le_trans a (up w), b, c⟩
  case keepLog =>
    rw [book, acks]
    intro j w n i h hi own
    have jlen := inv.place h hi
    apply g.has (l := u.log w) jlen
    by_cases e : w = v
    · subst e; rw [logV]
      rcases inv.keepLog j w n i h hi own with dead | has
      · exact .inl dead
      · have ⟨jterm, _, jwon⟩ := inv.ack j w n h
        rcases Nat.lt_or_eq_of_le (Nat.le_trans jterm le) with lt | eq
        · rcases inv.keepBook j t i jwon wonT lt jlen own with dead | has'
          · exact .inl dead
          · exact .inr (stays _ has has')
        · subst eq; exact .inr (stays _ has (List.take_prefix _ _))
    · rw [log w e]; exact inv.keepLog j w n i h hi own
  case keepBallot =>
    rw [grants, book, ballot, acks]
    intro j j' w d' n i hg lt h hi own
    exact g.has (inv.place h hi) (inv.keepBallot j j' w d' n i hg lt h hi own)
  case keepBook =>
    rw [won, book]
    exact fun j j' i hj hj' lt jlen own => g.has jlen (inv.keepBook j j' i hj hj' lt jlen own)
  case commit =>
    rw [commit]
    intro w; by_cases e : w = v
    · subst e; rw [logV, self]
      apply g.safe (Nat.le_refl _)
      obtain ⟨clen, why⟩ := inv.commit w
      rcases why with z | ⟨j, i, hj, hw, hst, hp⟩
      · rw [z]; exact ⟨Nat.zero_le _, .inl rfl⟩
      · have inBook := hp.trans (inv.later meet hst hw wonT (Nat.le_trans hj le))
        have kept := stays _ (List.take_prefix _ _) inBook
        have plen : ((s.log w).take (s.commit w)).length = s.commit w := by simp only [List.length_take]; omega
        have same := take_of_prefix kept
        rw [plen] at same
        refine ⟨by have := kept.length_le; omega, .inr ⟨j, i, Nat.le_trans hj le, hw, hst, ?_⟩⟩
        rw [same]; exact hp
    · rw [log w e]; exact g.safe (up w) (inv.commit w)

end Raft
