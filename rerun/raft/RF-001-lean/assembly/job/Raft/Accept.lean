import Raft.Inv
namespace Raft

theorem keepsAccept : KeepsAccept := by
  intro S _ Q s v t p k m all es l meet inv msg front le len fits merged
  obtain ⟨wonT, long, kEq, parts, safe⟩ := inv.sent t p k all m msg
  -- The first entries of the message are in the book as well.
  have parts : (s.book t).take (p + es.length) = (s.book t).take p ++ es := by
    obtain ⟨rest, hr⟩ := front
    have e := congrArg (List.take (p + es.length)) parts
    have size : ((s.book t).take p).length = p := by simp only [List.length_take]; omega
    have more : all.length = es.length + rest.length := by rw [← hr, List.length_append]
    rw [List.take_take, show min (p + es.length) (p + all.length) = p + es.length by omega, ← hr,
      ← List.append_assoc, List.take_append_of_le_length (by rw [List.length_append, size]; exact Nat.le_refl _),
      List.take_of_length_le (l := (s.book t).take p ++ es) (by rw [List.length_append, size]; exact Nat.le_refl _)] at e
    exact e
  have long : p + es.length ≤ (s.book t).length := by
    have := front.length_le; omega
  -- The entry before the new ones agrees, so everything before it agrees.
  have head : (s.log v).take p = (s.book t).take p := by
    rcases Nat.eq_zero_or_pos p with z | pos
    · subst z; simp
    · have a := (inv.goodLog v (p - 1) (by omega)).1
      have b := (inv.goodBook t (p - 1) (by omega)).1
      rw [show p - 1 + 1 = p by omega] at a b
      rw [fits, kEq] at a
      exact same_prefix a b (by simp only [List.length_take]; omega)
  generalize hN : p + es.length = N at *
  have target : (s.log v).take p ++ es = (s.book t).take N := by rw [head, parts]
  rw [target] at merged
  have tlen : ((s.book t).take N).length = N := by simp only [List.length_take]; omega
  -- The terms agree only if the entries do: the last entry brings the whole book of its term with it.
  have whole : Agrees ((s.book t).take N) (s.log v) → (s.book t).take N <+: s.log v := by
    intro h
    rcases Nat.eq_zero_or_pos N with z | pos
    · subst z; simp
    · have room := h.length
      have same := h.termAt N (by omega)
      rw [termAt_take _ _ _ (Nat.le_refl _)] at same
      have a := (inv.goodLog v (N - 1) (by omega)).1
      have b := (inv.goodBook t (N - 1) (by omega)).1
      rw [show N - 1 + 1 = N by omega] at a b
      rw [← same] at a
      rw [same_prefix b a (by simp only [List.length_take]; omega)]
      exact List.take_prefix _ _
  have merged : Joined (s.log v) ((s.book t).take N) l := by
    cases merged with
    | keep h => exact .keep (whole h)
    | replace h =>
      refine .replace fun p => h ?_
      obtain ⟨c, hc⟩ := p
      exact ⟨c.map Entry.term, by rw [← List.map_append, hc]⟩
  have got : (s.book t).take N <+: l := by
    cases merged with
    | keep h => exact h
    | replace h => exact List.prefix_refl _
  -- What the old log and the book of the leader have in common stays in the log.
  have stays : ∀ P : Log, P <+: s.log v → P <+: s.book t → P <+: l := by
    intro P a b
    cases merged with
    | keep h => exact a
    | replace h =>
      by_cases short : P.length ≤ N
      · exact List.prefix_of_prefix_length_le b (List.take_prefix _ _) (by omega)
      · exact absurd ((List.prefix_of_prefix_length_le (List.take_prefix N _) b (by omega)).trans a) h
  have good : Good s l := by
    cases merged with
    | keep h => exact inv.goodLog v
    | replace h => exact (inv.goodBook t).take N
  have mono : Mono l := by
    cases merged with
    | keep h => exact inv.monoLog v
    | replace h => exact (inv.monoBook t).take N
  clear merged target
  generalize hs : ({ s with
      term := put s.term v t, voted := put s.voted v (if t = s.term v then s.voted v else none),
      role := put s.role v .follower, log := put s.log v l,
      commit := put s.commit v (max (s.commit v) (min m N)),
      acks := fun t' v' n => s.acks t' v' n ∨ (t' = t ∧ v' = v ∧ n = N) } : State S) = u
  have self : u.term v = t := by subst hs; simp [put]
  have other : ∀ w, w ≠ v → u.term w = s.term w := by intro w h; subst hs; simp [put, h]
  have up : ∀ w, s.term w ≤ u.term w := by
    intro w; by_cases e : w = v
    · subst e; omega
    · rw [other w e]; exact Nat.le_refl _
  have logV : u.log v = l := by subst hs; simp [put]
  have log : ∀ w, w ≠ v → u.log w = s.log w := by intro w h; subst hs; simp [put, h]
  have commitV : u.commit v = max (s.commit v) (min m N) := by subst hs; simp [put]
  have commit : ∀ w, w ≠ v → u.commit w = s.commit w := by intro w h; subst hs; simp [put, h]
  have votedV : u.voted v = if t = s.term v then s.voted v else none := by subst hs; simp [put]
  have voted : ∀ w, w ≠ v → u.voted w = s.voted w := by intro w h; subst hs; simp [put, h]
  have roleV : u.role v = .follower := by subst hs; simp [put]
  have role : ∀ w, w ≠ v → u.role w = s.role w := by intro w h; subst hs; simp [put, h]
  have acks : ∀ k w n, u.acks k w n ↔ s.acks k w n ∨ (k = t ∧ w = v ∧ n = N) := by
    intro k w n; subst hs; exact Iff.rfl
  have book : u.book = s.book := by subst hs; rfl
  have won : u.won = s.won := by subst hs; rfl
  have asks : u.asks = s.asks := by subst hs; rfl
  have grants : u.grants = s.grants := by subst hs; rfl
  have ballot : u.ballot = s.ballot := by subst hs; rfl
  have sent : u.sent = s.sent := by subst hs; rfl
  clear hs
  have g : Grow s u := by
    refine ⟨up, by rw [won]; exact fun _ h => h, by rw [book]; exact fun _ => List.prefix_refl _, ?_, ?_⟩
    · exact fun k w n h => (acks k w n).2 (.inl h)
    · intro k w n h
      rcases (acks k w n).1 h with h | ⟨rfl, rfl, rfl⟩
      · exact .inl h
      · exact .inr le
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
    rw [won, book]
    intro j w n h
    rcases (acks j w n).1 h with h | ⟨rfl, rfl, rfl⟩
    · obtain ⟨a, b, c⟩ := inv.ack j w n h
      exact ⟨Nat.le_trans a (up w), b, c⟩
    · exact ⟨by omega, long, wonT⟩
  case keepLog =>
    rw [book]
    intro j w n i h hi own
    rcases (acks j w n).1 h with h | ⟨rfl, rfl, rfl⟩
    · have jlen := inv.place h hi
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
    · right; rw [book, logV]
      refine List.IsPrefix.trans ?_ got
      exact List.prefix_of_prefix_length_le (List.take_prefix _ _) (List.take_prefix _ _)
        (by simp only [List.length_take]; omega)
  case keepBallot =>
    rw [grants, book, ballot]
    intro j j' w d n i hg lt h hi own
    rcases (acks j w n).1 h with h | ⟨rfl, rfl, rfl⟩
    · exact g.has (inv.place h hi) (inv.keepBallot j j' w d n i hg lt h hi own)
    · have := (inv.grantTerm j' _ d hg).1; omega
  case keepBook =>
    rw [won, book]
    exact fun j j' i hj hj' lt jlen own => g.has jlen (inv.keepBook j j' i hj hj' lt jlen own)
  case commit =>
    intro w; by_cases e : w = v
    · subst e; rw [commitV, logV, self]
      have first : Safe Q s t (s.commit w) l := by
        obtain ⟨clen, why⟩ := inv.commit w
        rcases why with z | ⟨j, i, hj, hw, hst, hp⟩
        · rw [z]; exact ⟨Nat.zero_le _, .inl rfl⟩
        · have inBook := hp.trans (inv.later meet hst hw wonT (Nat.le_trans hj le))
          have inLog := stays _ (List.take_prefix _ _) inBook
          have plen : ((s.log w).take (s.commit w)).length = s.commit w := by simp only [List.length_take]; omega
          have same := take_of_prefix inLog
          rw [plen] at same
          refine ⟨by have := inLog.length_le; omega, .inr ⟨j, i, Nat.le_trans hj le, hw, hst, ?_⟩⟩
          rw [same]; exact hp
      have second : Safe Q s t (min m N) l := by
        obtain ⟨clen, why⟩ := safe
        have inLog : (s.book t).take (min m N) <+: l := by
          refine List.IsPrefix.trans ?_ got
          exact List.prefix_of_prefix_length_le (List.take_prefix _ _) (List.take_prefix _ _)
            (by simp only [List.length_take]; omega)
        have plen : ((s.book t).take (min m N)).length = min m N := by simp only [List.length_take]; omega
        have same := take_of_prefix inLog
        rw [plen] at same
        refine ⟨by have := inLog.length_le; omega, ?_⟩
        rcases why with z | ⟨j, i, hj, hw, hst, hp⟩
        · left; omega
        · refine .inr ⟨j, i, hj, hw, hst, ?_⟩
          rw [same]
          refine List.IsPrefix.trans ?_ hp
          exact List.prefix_of_prefix_length_le (List.take_prefix _ _) (List.take_prefix _ _)
            (by simp only [List.length_take]; omega)
      apply g.safe (Nat.le_refl _)
      rcases Nat.le_total (s.commit w) (min m N) with h | h
      · rw [Nat.max_eq_right h]; exact second
      · rw [Nat.max_eq_left h]; exact first
    · rw [commit w e, log w e]; exact g.safe (up w) (inv.commit w)

end Raft
