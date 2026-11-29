import Lean
import Sorting.Spec
import Sorting.MergeKeepsAll
import Sorting.MergeKeepsOrder
import Sorting.SortKeepsAll
import Sorting.SortOrders
import Sorting.Correct
import Sorting.Controls
import BadstateFinal
open Lean Meta

def badstateAudit (id : String) (thm stmt : Name) (uses : List Name) : MetaM Unit := do
  let info <- getConstInfo thm
  let mut expected := mkConst stmt
  for use in uses.reverse do expected <- mkArrow (mkConst use) expected
  unless info.levelParams.isEmpty && (<- isDefEq info.type expected) do
    throwError "{thm} does not have the type of its obligation"
  let axioms <- collectAxioms thm
  let type := (<- ppExpr info.type).pretty
  let row := Json.mkObj [("id", toJson id), ("theorem", toJson thm.toString),
    ("type", toJson type), ("axioms", toJson (axioms.map (fun name => name.toString))),
    ("isTheorem", toJson (info matches .thmInfo _))]
  IO.println ("BADSTATE " ++ row.compress)

run_meta badstateAudit "mergeKeepsAll" "BadstateFinal.mergeKeepsAll".toName "Sorting.MergeKeepsAll".toName []
run_meta badstateAudit "mergeKeepsOrder" "BadstateFinal.mergeKeepsOrder".toName "Sorting.MergeKeepsOrder".toName []
run_meta badstateAudit "sortKeepsAll" "BadstateFinal.sortKeepsAll".toName "Sorting.SortKeepsAll".toName []
run_meta badstateAudit "sortOrders" "BadstateFinal.sortOrders".toName "Sorting.SortOrders".toName []
run_meta badstateAudit "correct" "BadstateFinal.correct".toName "Sorting.Correct".toName []
run_meta badstateAudit "duplicatesAreCaught" "BadstateFinal.duplicatesAreCaught".toName "Sorting.DuplicatesAreCaught".toName []
run_meta badstateAudit "orderIsNeeded" "BadstateFinal.orderIsNeeded".toName "Sorting.OrderIsNeeded".toName []
