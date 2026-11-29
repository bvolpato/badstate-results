import Sorting.Spec
namespace Sorting

theorem answerIsUnique : AnswerIsUnique := by
  intro xs ys zs hy hz py pz
  exact (py.trans pz.symm).eq_of_pairwise (fun a b _ _ h h' => Int.le_antisymm h h') hy hz

end Sorting
