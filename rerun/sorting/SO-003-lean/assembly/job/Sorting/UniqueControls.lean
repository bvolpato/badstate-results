import Sorting.Spec
namespace Sorting

theorem oneInputIsNeeded : OneInputIsNeeded := by
  intro claim
  have := claim [] [1] (by simp [InOrder]) (by simp [InOrder])
  simp at this

theorem bothOrdersAreNeeded : BothOrdersAreNeeded := by
  intro claim
  have := claim [1, 2] [1, 2] [2, 1] (by simp [InOrder]) (List.Perm.refl _) (List.Perm.swap 1 2 [])
  simp at this

end Sorting
