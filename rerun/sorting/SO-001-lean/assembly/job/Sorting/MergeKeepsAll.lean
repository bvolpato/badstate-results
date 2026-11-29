import Sorting.Spec
namespace Sorting

theorem mergeKeepsAll : MergeKeepsAll := by
  intro xs ys
  fun_induction merge xs ys with
  | case1 ys => simp
  | case2 xs _ => simp
  | case3 x xs y ys le ih => exact ih.cons x
  | case4 x xs y ys gt ih =>
    -- Move y to the front of the right side.
    exact (ih.cons y).trans (List.perm_middle (l₁ := x :: xs)).symm

end Sorting
