import Sorting.Spec
namespace Sorting

theorem sortOrders (order : MergeKeepsOrder) : SortOrders := by
  intro xs
  fun_induction sort xs with
  | case1 xs short =>
    match xs, short with
    | [], _ => exact List.Pairwise.nil
    | [x], _ => exact List.pairwise_singleton _ x
    | _ :: _ :: _, short => simp at short
  | case2 xs long left right => exact order _ _ left right

end Sorting
