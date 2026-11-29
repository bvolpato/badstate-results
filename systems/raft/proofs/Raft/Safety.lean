import Raft.Inv
namespace Raft

theorem electionSafety (all : Invariant) : ElectionSafety := by
  intro S _ Q s meet reach a b ha hb eq
  have inv := all S Q s meet reach
  have x := (inv.lead a ha).1
  have y := (inv.lead b hb).1
  rw [eq, y] at x
  exact (Option.some.inj x).symm

theorem logMatching (all : Invariant) : LogMatching := by
  intro S _ Q s meet reach a b i ha hb eq
  have inv := all S Q s meet reach
  have x := (inv.goodLog a i ha).1
  have y := (inv.goodLog b i hb).1
  rw [eq] at x
  exact same_prefix x y (by simp only [List.length_take]; omega)

theorem leaderCompleteness (all : Invariant) : LeaderCompleteness := by
  intro S _ Q s meet reach t t' m stored lt won
  have inv := all S Q s meet reach
  have wonT : s.won t ≠ none := by
    intro h
    have := stored.2.2.1
    rw [inv.bookNone t h] at this
    have := stored.2.1
    simp_all
  exact inv.later meet stored wonT won (Nat.le_of_lt lt)

section
variable {S : Type} [DecidableEq S] {Q : Quorums S} {s t : State S}

/-- Every step leaves in place what `Grow` says. -/
theorem Step.grow (meet : Q.meet) (inv : Inv Q s) (h : Step Q ownTerm s t) : Grow s t := by
  cases h with
  | timeout c =>
    refine ⟨fun w => ?_, fun _ h => h, fun _ => List.prefix_refl _, fun _ _ _ h => h, fun _ _ _ h => .inl h⟩
    simp only [put]; split <;> simp_all
  | vote v c k i j a b d e =>
    refine ⟨fun w => ?_, fun _ h => h, fun _ => List.prefix_refl _, fun _ _ _ h => h, fun _ _ _ h => .inl h⟩
    simp only [put]; split <;> simp_all
  | win c q cand quorum votes =>
    have none : s.won (s.term c) = none := by
      cases h : s.won (s.term c) with
      | none => rfl
      | some d =>
        obtain ⟨q', hq', votes'⟩ := inv.wonQuorum _ d h
        obtain ⟨v, a, b⟩ := meet.1 q q' quorum hq'
        have := inv.grantOne _ v c d (votes v a) (votes' v b)
        subst this; exact absurd h (inv.cand c cand).2.1
    have empty := inv.bookNone _ none
    refine ⟨fun w => Nat.le_refl _, fun k h => ?_, fun k => ?_, fun _ _ _ h => h, fun _ _ _ h => .inl h⟩
    · simp only [put]; split <;> simp_all
    · simp only [put]; split
      · next e => rw [e, empty]; exact List.nil_prefix
      · exact List.prefix_refl _
  | propose c x a =>
    refine ⟨fun w => Nat.le_refl _, fun k h => h, fun k => ?_, fun _ _ _ h => h, fun _ _ _ h => .inl h⟩
    simp only [put]; split
    · next e => rw [e, ← (inv.lead c a).2]; exact List.prefix_append _ _
    · exact List.prefix_refl _
  | send c p n a b =>
    exact ⟨fun _ => Nat.le_refl _, fun _ h => h, fun _ => List.prefix_refl _, fun _ _ _ h => h, fun _ _ _ h => .inl h⟩
  | cut v k p j m d e es a b c f g h i n =>
    refine ⟨fun w => ?_, fun _ h => h, fun _ => List.prefix_refl _, fun _ _ _ h => h, fun _ _ _ h => .inl h⟩
    simp only [put]; split <;> simp_all
  | accept v k p j m all es l a a' b d e f =>
    refine ⟨fun w => ?_, fun _ h => h, fun _ => List.prefix_refl _, fun _ _ _ h => .inl h, fun k' v' n h => ?_⟩
    · simp only [put]; split <;> simp_all
    · rcases h with old | ⟨rfl, rfl, rfl⟩
      · exact .inl old
      · exact .inr b
  | early v k p j m n es l a b c d e f =>
    exact ⟨fun _ => Nat.le_refl _, fun _ h => h, fun _ => List.prefix_refl _, fun _ _ _ h => h, fun _ _ _ h => .inl h⟩
  | self c a =>
    refine ⟨fun _ => Nat.le_refl _, fun _ h => h, fun _ => List.prefix_refl _, fun _ _ _ h => .inl h, fun k' v' n h => ?_⟩
    rcases h with old | ⟨rfl, rfl, rfl⟩
    · exact .inl old
    · exact .inr (Nat.le_refl _)
  | advance c m a b d =>
    exact ⟨fun _ => Nat.le_refl _, fun _ h => h, fun _ => List.prefix_refl _, fun _ _ _ h => h, fun _ _ _ h => .inl h⟩
  | newTerm v k a =>
    refine ⟨fun w => ?_, fun _ h => h, fun _ => List.prefix_refl _, fun _ _ _ h => h, fun _ _ _ h => .inl h⟩
    simp only [put]; split <;> simp_all <;> omega
  | restart v n a =>
    exact ⟨fun _ => Nat.le_refl _, fun _ h => h, fun _ => List.prefix_refl _, fun _ _ _ h => h, fun _ _ _ h => .inl h⟩

theorem Later.reach (r : Reach Q ownTerm s) (l : Later Q ownTerm s t) : Reach Q ownTerm t := by
  induction l with
  | now => exact r
  | step t u _ move ih => exact .step _ _ ih move

/-- What is committed stays committed. -/
theorem Later.safe (all : Invariant) (meet : Q.meet) (r : Reach Q ownTerm s) (l : Later Q ownTerm s t) {u n : Nat}
    {log : Log} (h : Safe Q s u n log) : Safe Q t u n log := by
  induction l with
  | now => exact h
  | step t w before move ih => exact (move.grow meet (all S Q t meet (before.reach r))).safe (Nat.le_refl _) ih

end

theorem stateMachineSafety (all : Invariant) : StateMachineSafety := by
  intro S _ Q s t meet reach later a b i ha hb
  have inv := all S Q t meet (later.reach reach)
  obtain ⟨la, wa⟩ := later.safe all meet reach ((all S Q s meet reach).commit a)
  obtain ⟨lb, wb⟩ := inv.commit b
  rcases wa with z | ⟨j, m, _, hj, sj, pj⟩
  · omega
  rcases wb with z | ⟨k, n, _, hk, sk, pk⟩
  · omega
  refine ⟨by omega, by omega, ?_⟩
  -- Both committed parts are in the book of the later leader.
  have both : ∃ u, (s.log a).take (s.commit a) <+: t.book u ∧ (t.log b).take (t.commit b) <+: t.book u := by
    rcases Nat.le_total j k with le | le
    · exact ⟨k, pj.trans (inv.later meet sj hj hk le), pk.trans (List.take_prefix _ _)⟩
    · exact ⟨j, pj.trans (List.take_prefix _ _), pk.trans (inv.later meet sk hk hj le)⟩
  obtain ⟨u, pa, pb⟩ := both
  have at_ : ∀ (l : Log) (c : Nat), i < c → c ≤ l.length → l.take c <+: t.book u → l[i]? = (t.book u)[i]? := by
    intro l c h1 h2 p
    obtain ⟨z, hz⟩ := p
    rw [← hz, List.getElem?_append_left (by simp only [List.length_take]; omega), List.getElem?_take]
    simp [h1]
  rw [at_ _ _ ha la pa, at_ _ _ hb lb pb]

end Raft
