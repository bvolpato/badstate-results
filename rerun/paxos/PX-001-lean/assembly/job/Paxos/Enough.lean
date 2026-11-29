import Paxos.Spec
namespace Paxos

structure Inv {A V : Type} (Q : Quorums A) (s : State A V) : Prop where
  one : ∀ b v w, s.proposal b v → s.proposal b w → v = w
  pos : ∀ b v, s.proposal b v → 0 < b
  votes : ∀ b a v, s.voted b a v → s.proposal b v ∧ b ≤ s.promise a
  last : ∀ a, match s.vote a with
    | none => ∀ b v, ¬ s.voted b a v
    | some (c, v) => s.voted c a v ∧ ∀ b w, s.voted b a w → b ≤ c
  answers : ∀ b a o, s.answer b a o → b ≤ s.promise a ∧ match o with
    | none => ∀ c v, c < b → ¬ s.voted c a v
    | some (c, v) => c < b ∧ s.voted c a v ∧ ∀ d w, d < b → s.voted d a w → d ≤ c
  /-- For each lower ballot, a quorum that asked has left that ballot and voted there for nothing else. -/
  main : ∀ b v c, s.proposal b v → 0 < c → c < b →
    ∃ d p, c < d ∧ Q.ask d p ∧ ∀ a, a ∈ p → c < s.promise a ∧ ∀ w, s.voted c a w → w = v

theorem inv {A V : Type} [DecidableEq A] (Q : Quorums A) (s : State A V) (reach : Reach Q Allowed s) : Inv Q s := by
  induction reach with
  | start => constructor <;> simp [start]
  | step s t _ move ih =>
    cases move with
    | answer b a low =>
      have up : ∀ x, s.promise x ≤ put s.promise a b x := by
        intro x; simp only [put]; split
        · next e => subst e; omega
        · exact Nat.le_refl _
      exact { ih with
        votes := fun c x v h => ⟨(ih.votes c x v h).1, Nat.le_trans (ih.votes c x v h).2 (up x)⟩
        answers := fun c x o h => by
          rcases h with h | ⟨rfl, rfl, rfl⟩
          · exact ⟨Nat.le_trans (ih.answers c x o h).1 (up x), (ih.answers c x o h).2⟩
          · refine ⟨by simp [put], ?_⟩
            have l := ih.last x
            cases e : s.vote x with
            | none => rw [e] at l; exact fun d v _ => l d v
            | some z =>
              obtain ⟨d, v⟩ := z
              rw [e] at l
              have := (ih.votes d x v l.1).2
              exact ⟨by omega, l.1, fun i w _ => l.2 i w⟩
        main := fun c v d h pos lt => by
          obtain ⟨e, p, le, ask, all⟩ := ih.main c v d h pos lt
          exact ⟨e, p, le, ask, fun x hx => ⟨Nat.lt_of_lt_of_le (all x hx).1 (up x), (all x hx).2⟩⟩ }
    | propose b q v pos fresh ask pick =>
      exact { ih with
        one := fun c x y hx hy => by
          rcases hx with hx | ⟨rfl, rfl⟩ <;> rcases hy with hy | ⟨e, rfl⟩
          · exact ih.one c x y hx hy
          · subst e; exact absurd hx (fresh x)
          · exact absurd hy (fresh y)
          · rfl
        pos := fun c x h => by
          rcases h with h | ⟨rfl, _⟩
          · exact ih.pos c x h
          · exact pos
        votes := fun c x y h => ⟨.inl (ih.votes c x y h).1, (ih.votes c x y h).2⟩
        main := fun c x d h dpos lt => by
          rcases h with h | ⟨rfl, rfl⟩
          · exact ih.main c x d h dpos lt
          obtain ⟨last, answered, found⟩ := pick
          rcases found with none | ⟨a, k, aq, some, high⟩
          · -- No member voted before, so no member voted in ballot `d`.
            refine ⟨c, q, lt, ask, fun y hy => ?_⟩
            have r := ih.answers c y _ (answered y hy)
            rw [none y hy] at r
            exact ⟨Nat.lt_of_lt_of_le lt r.1, fun w hw => absurd hw (r.2 d w lt)⟩
          · have r := ih.answers c a _ (answered a aq)
            rw [some] at r
            have prop := (ih.votes k a x r.2.2.1).1
            by_cases low : d < k
            · exact ih.main k x d prop dpos low
            · refine ⟨c, q, lt, ask, fun y hy => ?_⟩
              have ry := ih.answers c y _ (answered y hy)
              refine ⟨Nat.lt_of_lt_of_le lt ry.1, fun w hw => ?_⟩
              cases e : last y with
              | none => rw [e] at ry; exact absurd hw (ry.2 d w lt)
              | some z =>
                obtain ⟨i, u⟩ := z
                rw [e] at ry
                have h1 := ry.2.2.2 d w lt hw
                have h2 := high y i u hy e
                have : d = k := by omega
                subst this
                exact ih.one d w x (ih.votes d y w hw).1 prop }
    | accept b a v prop low =>
      have up : ∀ x, s.promise x ≤ put s.promise a b x := by
        intro x; simp only [put]; split
        · next e => subst e; omega
        · exact Nat.le_refl _
      exact { ih with
        votes := fun c x w h => by
          rcases h with h | ⟨rfl, rfl, rfl⟩
          · exact ⟨(ih.votes c x w h).1, Nat.le_trans (ih.votes c x w h).2 (up x)⟩
          · exact ⟨prop, by simp [put]⟩
        last := fun x => by
          by_cases e : x = a
          · subst e
            simp only [put, ite_true]
            refine ⟨by simp, fun c w h => ?_⟩
            rcases h with h | ⟨rfl, _, _⟩
            · exact Nat.le_trans (ih.votes c x w h).2 low
            · exact Nat.le_refl _
          · have l := ih.last x
            simp only [put, e, ite_false, false_and, and_false, or_false]
            exact l
        answers := fun c x o h => by
          have old := ih.answers c x o h
          refine ⟨Nat.le_trans old.1 (up x), ?_⟩
          -- A new vote is not in a ballot below the answer.
          have new : ∀ d, d < c → ¬ (d = b ∧ x = a) := by
            rintro d lt ⟨rfl, rfl⟩; have := old.1; omega
          cases o with
          | none =>
            intro d w lt h
            rcases h with h | ⟨e, e', _⟩
            · exact old.2 d w lt h
            · exact new d lt ⟨e, e'⟩
          | some z =>
            obtain ⟨i, u⟩ := z
            refine ⟨old.2.1, .inl old.2.2.1, fun d w lt h => ?_⟩
            rcases h with h | ⟨e, e', _⟩
            · exact old.2.2.2 d w lt h
            · exact absurd ⟨e, e'⟩ (new d lt)
        main := fun c x d h pos lt => by
          obtain ⟨e, p, le, ask, all⟩ := ih.main c x d h pos lt
          refine ⟨e, p, le, ask, fun y hy => ⟨Nat.lt_of_lt_of_le (all y hy).1 (up y), fun w hw => ?_⟩⟩
          rcases hw with hw | ⟨rfl, rfl, _⟩
          · exact (all y hy).2 w hw
          · have := (all y hy).1; omega }

theorem meetingIsEnough : MeetingIsEnough := by
  intro A V _ Q usable meet s v w reach cv cw
  have i := inv Q s reach
  have some : ∀ {b : Nat} {p : List A}, Q.tell b p → 0 < b → ∃ a, a ∈ p := by
    intro b p tp pos
    have ne := (usable b pos).2.2 p tp
    cases p with
    | nil => exact absurd rfl ne
    | cons a l => exact ⟨a, List.mem_cons_self⟩
  have half : ∀ (v w : V) b c p q, 0 < c → c ≤ b → Q.tell b p → (∀ a, a ∈ p → s.voted b a v) →
      Q.tell c q → (∀ a, a ∈ q → s.voted c a w) → v = w := by
    intro v w b c p q pos le tp hv tq hw
    obtain ⟨a, ha⟩ := some tp (Nat.lt_of_lt_of_le pos le)
    obtain ⟨d, hd⟩ := some tq pos
    have pv := (i.votes b a v (hv a ha)).1
    have pw := (i.votes c d w (hw d hd)).1
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · obtain ⟨e, r, ce, ask, all⟩ := i.main b v c pv pos lt
      obtain ⟨x, xr, xq⟩ := meet e c r q pos ce ask tq
      exact ((all x xr).2 w (hw x xq)).symm
    · subst eq; exact i.one c v w pv pw
  obtain ⟨b, p, bpos, tp, hv⟩ := cv
  obtain ⟨c, q, cpos, tq, hw⟩ := cw
  rcases Nat.le_total c b with le | le
  · exact half v w b c p q cpos le tp hv tq hw
  · exact (half w v c b q p bpos le tq hw tp hv).symm

end Paxos
