import Paxos.Spec
namespace Paxos

/-- A list of different numbers below `n` has at most `n` members. -/
theorem short (n : Nat) : ∀ l : List Nat, l.Nodup → (∀ x, x ∈ l → x < n) → l.length ≤ n := by
  induction n with
  | zero =>
    intro l _ h
    cases l with
    | nil => exact Nat.le_refl _
    | cons x l => exact absurd (h x List.mem_cons_self) (by omega)
  | succ n ih =>
    intro l nodup h
    have e : (l.erase n).length ≤ n := by
      apply ih
      · exact nodup.erase n
      · intro x hx
        have := (nodup.mem_erase_iff).1 hx
        have := h x this.2
        have : x ≠ n := ‹x ≠ n ∧ _›.1
        omega
    have := List.length_erase_le (a := n) (l := l)
    by_cases m : n ∈ l
    · rw [List.length_erase_of_mem m] at e; omega
    · rw [List.erase_of_not_mem m] at e; omega

theorem shortFin {n : Nat} (l : List (Fin n)) (h : l.Nodup) : l.length ≤ n := by
  have := short n (l.map Fin.val) (by
    rw [List.Nodup, List.pairwise_map]
    exact h.imp fun ne e => ne (Fin.ext e)) (by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact y.isLt)
  simpa using this

theorem nodupRange (n : Nat) : (List.finRange n).Nodup := List.nodup_finRange n

theorem sizes (exact_ : Exact) : Sizes := by
  intro n p q V v w ne ppos qpos pn qn
  have first : ((List.finRange n).take p).Nodup ∧ ((List.finRange n).take p).length = p := by
    refine ⟨(nodupRange n).sublist (List.take_sublist _ _), ?_⟩
    simp only [List.length_take, List.length_finRange]; omega
  have second : ∀ k, k ≤ n → ((List.finRange n).drop k).Nodup ∧ ((List.finRange n).drop k).length = n - k := by
    intro k _
    refine ⟨(nodupRange n).sublist (List.drop_sublist _ _), ?_⟩
    simp only [List.length_drop, List.length_finRange]
  have usable : Usable (A := Fin n) ⟨fun _ l => l.Nodup ∧ l.length = p, fun _ l => l.Nodup ∧ l.length = q⟩ := by
    intro b _
    refine ⟨⟨_, first⟩, ⟨_, ⟨(nodupRange n).sublist (List.take_sublist q _), by
      simp only [List.length_take, List.length_finRange]; omega⟩⟩, ?_⟩
    rintro l ⟨_, len⟩ rfl
    simp at len; omega
  rw [exact_ (Fin n) V _ v w ne usable]
  constructor
  · intro meet
    apply Classical.byContradiction
    intro few
    -- The first `p` and the next `q` acceptors share nobody.
    obtain ⟨a, ha, hb⟩ := meet 2 1 ((List.finRange n).take p) (((List.finRange n).drop p).take q) (by decide)
      (by decide) first ⟨((second p pn).1).sublist (List.take_sublist _ _), by
        simp only [List.length_take, (second p pn).2]; omega⟩
    have hb := List.mem_of_mem_take hb
    have all := nodupRange n
    rw [← List.take_append_drop p (List.finRange n), List.nodup_append] at all
    exact all.2.2 a ha a hb rfl
  · intro many b c l m _ _ hl hm
    apply Classical.byContradiction
    intro apart
    have : (l ++ m).Nodup := by
      rw [List.nodup_append]
      exact ⟨hl.1, hm.1, fun a ha d hd e => apart ⟨a, ha, e ▸ hd⟩⟩
    have := shortFin _ this
    rw [List.length_append] at this
    have h1 : l.length = p := hl.2
    have h2 : m.length = q := hm.2
    omega

end Paxos
