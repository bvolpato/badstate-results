import Sorting.Spec
namespace Sorting

theorem correct (orders : SortOrders) (keeps : SortKeepsAll) : Correct :=
  fun xs => ⟨orders xs, keeps xs⟩

end Sorting
