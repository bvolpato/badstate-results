import BinarySearch.Spec
import BinarySearch.MidInside
import BinarySearch.FoundIsRight
import BinarySearch.MissMeansAbsent
import BinarySearch.Correct
import BinarySearch.Controls

theorem BadstateFinal.midInside : BinarySearch.MidInside := BinarySearch.midInside
theorem BadstateFinal.foundIsRight : BinarySearch.FoundIsRight := BinarySearch.foundIsRight BadstateFinal.midInside
theorem BadstateFinal.missMeansAbsent : BinarySearch.MissMeansAbsent := BinarySearch.missMeansAbsent BadstateFinal.midInside
theorem BadstateFinal.correct : BinarySearch.Correct := BinarySearch.correct BadstateFinal.foundIsRight BadstateFinal.missMeansAbsent
theorem BadstateFinal.orderIsNeeded : BinarySearch.OrderIsNeeded := BinarySearch.orderIsNeeded
theorem BadstateFinal.offByOneIsCaught : BinarySearch.OffByOneIsCaught := BinarySearch.offByOneIsCaught
