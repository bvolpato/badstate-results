import Sorting.Spec
import Sorting.MergeKeepsAll
import Sorting.MergeKeepsOrder
import Sorting.SortKeepsAll
import Sorting.SortOrders
import Sorting.Correct
import Sorting.Controls

theorem BadstateFinal.mergeKeepsAll : Sorting.MergeKeepsAll := Sorting.mergeKeepsAll
theorem BadstateFinal.mergeKeepsOrder : Sorting.MergeKeepsOrder := Sorting.mergeKeepsOrder BadstateFinal.mergeKeepsAll
theorem BadstateFinal.sortKeepsAll : Sorting.SortKeepsAll := Sorting.sortKeepsAll BadstateFinal.mergeKeepsAll
theorem BadstateFinal.sortOrders : Sorting.SortOrders := Sorting.sortOrders BadstateFinal.mergeKeepsOrder
theorem BadstateFinal.correct : Sorting.Correct := Sorting.correct BadstateFinal.sortOrders BadstateFinal.sortKeepsAll
theorem BadstateFinal.duplicatesAreCaught : Sorting.DuplicatesAreCaught := Sorting.duplicatesAreCaught
theorem BadstateFinal.orderIsNeeded : Sorting.OrderIsNeeded := Sorting.orderIsNeeded
