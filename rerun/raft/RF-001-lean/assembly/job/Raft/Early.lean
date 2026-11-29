import Raft.Inv
namespace Raft

section
variable {S : Type} [DecidableEq S] {Q : Quorums S} {s : State S} {v : S} {t p k m : Nat} {es : List Entry}

omit [DecidableEq S] in
/-- The entry before the new ones agrees, so everything before it agrees. -/
theorem Inv.head (inv : Inv Q s) (msg : s.sent t p k es m) (len : p ≤ (s.log v).length)
    (fits : termAt (s.log v) p = k) : (s.log v).take p = (s.book t).take p := by
  obtain ⟨_, long, kEq, _, _⟩ := inv.sent t p k es m msg
  rcases Nat.eq_zero_or_pos p with z | pos
  · subst z; simp
  · have a := (inv.goodLog v (p - 1) (by omega)).1
    have b := (inv.goodBook t (p - 1) (by omega)).1
    rw [show p - 1 + 1 = p by omega] at a b
    rw [fits, kEq] at a
    exact same_prefix a b (by simp only [List.length_take]; omega)

/-- The log on the disk is a part of one that a leader had, and it has what the old log and the book share. -/
theorem Inv.partly (inv : Inv Q s) (msg : s.sent t p k es m) (len : p ≤ (s.log v).length)
    (fits : termAt (s.log v) p = k) {l : Log} (h : Partly (s.log v) p es l) :
    Good s l ∧ Mono l ∧ ∀ P : Log, P <+: s.log v → P <+: s.book t → P <+: l := by
  have head := inv.head msg len fits
  obtain ⟨_, long, _, parts, _⟩ := inv.sent t p k es m msg
  cases h with
  | cut d e inLog less inNew differ =>
    rw [head, ← parts, termAt_take _ _ _ (by omega)] at differ
    refine ⟨(inv.goodLog v).take d, (inv.monoLog v).take d, fun P a b => ?_⟩
    apply prefix_take a
    apply Classical.byContradiction
    intro big
    exact differ ((termAt_prefix a (e + 1) (by omega)).symm.trans (termAt_prefix b (e + 1) (by omega)))
  | wrote first _ front merged =>
    obtain ⟨rest, hr⟩ := front
    have more : es.length = first.length + rest.length := by rw [← hr, List.length_append]
    have size : ((s.book t).take p).length = p := by simp only [List.length_take]; omega
    have target : (s.log v).take p ++ first = (s.book t).take (p + first.length) := by
      have e := congrArg (List.take (p + first.length)) parts
      rw [List.take_take, show min (p + first.length) (p + es.length) = p + first.length by omega, ← hr,
        ← List.append_assoc, List.take_append_of_le_length (by rw [List.length_append, size]; exact Nat.le_refl _),
        List.take_of_length_le (l := (s.book t).take p ++ first) (by rw [List.length_append, size]; exact Nat.le_refl _)] at e
      rw [head, e]
    rw [target] at merged
    have tlen : ((s.book t).take (p + first.length)).length = p + first.length := by
      simp only [List.length_take]; omega
    cases merged with
    | keep h => exact ⟨inv.goodLog v, inv.monoLog v, fun _ a _ => a⟩
    | replace h =>
      refine ⟨(inv.goodBook t).take _, (inv.monoBook t).take _, fun P a b => ?_⟩
      by_cases short : P.length ≤ p + first.length
      · exact List.prefix_of_prefix_length_le b (List.take_prefix _ _) (by omega)
      · refine absurd ?_ h
        obtain ⟨c, hc⟩ := (List.prefix_of_prefix_length_le (List.take_prefix (p + first.length) _) b (by omega)).trans a
        exact ⟨c.map Entry.term, by rw [← List.map_append, hc]⟩

end

theorem keepsEarly : KeepsEarly := by
  intro S _ Q s v t p k m n es l meet inv msg le len fits part less
  obtain ⟨wonT, _, _, _, _⟩ := inv.sent t p k es m msg
  obtain ⟨good, mono, stays⟩ := inv.partly msg len fits part
  generalize hs : ({ s with role := put s.role v .follower, log := put s.log v l, commit := put s.commit v n } : State S) = u
  have term : u.term = s.term := by subst hs; rfl
  have voted : u.voted = s.voted := by subst hs; rfl
  have logV : u.log v = l := by subst hs; simp [put]
  have log : ∀ w, w ≠ v → u.log w = s.log w := by intro w h; subst hs; simp [put, h]
  have commitV : u.commit v = n := by subst hs; simp [put]
  have commit : ∀ w, w ≠ v → u.commit w = s.commit w := by intro w h; subst hs; simp [put, h]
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
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [term]; exact fun _ => Nat.le_refl _
    · rw [won]; exact fun _ h => h
    · rw [book]; exact fun _ => List.prefix_refl _
    · rw [acks]; exact fun _ _ _ h => h
    · rw [acks]; exact fun _ _ _ h => .inl h
  constructor
  case grantTerm => rw [grants, term, voted]; exact inv.grantTerm
  case grantOne => rw [grants]; exact inv.grantOne
  case grantAsk => rw [grants, asks, ballot]; exact inv.grantAsk
  case askTerm => rw [asks, term]; exact inv.askTerm
  case askOne => rw [asks]; exact inv.askOne
  case cand =>
    intro d hd
    by_cases e : d = v
    · subst e; rw [roleV] at hd; cases hd
    · rw [role d e] at hd; rw [asks, won, term, log d e]; exact inv.cand d hd
  case wonQuorum => rw [won, grants]; exact inv.wonQuorum
  case wonTerm => rw [won, term]; exact inv.wonTerm
  case bookNone => rw [won, book]; exact inv.bookNone
  case lead =>
    intro d hd
    by_cases e : d = v
    · subst e; rw [roleV] at hd; cases hd
    · rw [role d e] at hd; rw [won, book, term, log d e]; exact inv.lead d hd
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
    · rw [role d e] at hd; rw [term, log d e] at lt; rw [grants, term]; exact inv.late d i hd lt
  case termBook => rw [book]; exact inv.termBook
  case sent =>
    rw [sent, won, book]
    intro j p' i es' m' h
    obtain ⟨a, b, c, d, e⟩ := inv.sent j p' i es' m' h
    exact ⟨a, b, c, d, g.safe (Nat.le_refl _) e⟩
  case ack => rw [won, book, acks, term]; exact inv.ack
  case keepLog =>
    rw [book, acks]
    intro j w n' i h hi own
    have jlen := inv.place h hi
    apply g.has (l := u.log w) jlen
    by_cases e : w = v
    · subst e; rw [logV]
      rcases inv.keepLog j w n' i h hi own with dead | has
      · exact .inl dead
      · have ⟨jterm, _, jwon⟩ := inv.ack j w n' h
        rcases Nat.lt_or_eq_of_le (Nat.le_trans jterm le) with lt | eq
        · rcases inv.keepBook j t i jwon wonT lt jlen own with dead | has'
          · exact .inl dead
          · exact .inr (stays _ has has')
        · subst eq; exact .inr (stays _ has (List.take_prefix _ _))
    · rw [log w e]; exact inv.keepLog j w n' i h hi own
  case keepBallot =>
    rw [grants, book, ballot, acks]
    intro j j' w d' n' i hg lt h hi own
    exact g.has (inv.place h hi) (inv.keepBallot j j' w d' n' i hg lt h hi own)
  case keepBook =>
    rw [won, book]
    exact fun j j' i hj hj' lt jlen own => g.has jlen (inv.keepBook j j' i hj hj' lt jlen own)
  case commit =>
    intro w; rw [term]; by_cases e : w = v
    · subst e; rw [commitV, logV]
      apply g.safe (Nat.le_refl _)
      refine Safe.less ?_ less
      obtain ⟨clen, why⟩ := inv.commit w
      rcases why with z | ⟨j, i, hj, hw, hst, hp⟩
      · rw [z]; exact ⟨Nat.zero_le _, .inl rfl⟩
      · have inBook := hp.trans (inv.later meet hst hw wonT (Nat.le_trans hj le))
        have kept := stays _ (List.take_prefix _ _) inBook
        have plen : ((s.log w).take (s.commit w)).length = s.commit w := by simp only [List.length_take]; omega
        have same := take_of_prefix kept
        rw [plen] at same
        refine ⟨by have := kept.length_le; omega, .inr ⟨j, i, hj, hw, hst, ?_⟩⟩
        rw [same]; exact hp
    · rw [commit w e, log w e]; exact g.safe (Nat.le_refl _) (inv.commit w)

end Raft
