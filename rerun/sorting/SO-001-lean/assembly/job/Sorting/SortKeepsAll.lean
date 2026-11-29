import Sorting.Spec
namespace Sorting

theorem sortKeepsAll (keeps : MergeKeepsAll) : SortKeepsAll := by
  intro xs
  fun_induction sort xs with
  | case1 xs short => exact List.Perm.refl xs
  | case2 xs long left right =>
    have both := (keeps _ _).trans (left.append right)
    rwa [List.take_append_drop] at both

end Sorting
