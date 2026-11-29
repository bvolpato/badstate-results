import Sorting.Spec
namespace Sorting

theorem duplicatesAreCaught : DuplicatesAreCaught := by
  -- Merging [1] and [1] must give [1, 1]. The wrong merge gives [1].
  refine ⟨[1], [1], by simp [InOrder], by simp [InOrder], by simp [InOrder, badMerge], ?_⟩
  intro perm
  have := perm.length_eq
  simp [badMerge] at this

theorem orderIsNeeded : OrderIsNeeded := by
  intro claim
  have := claim [2, 1] []
  simp [InOrder, merge] at this

end Sorting
