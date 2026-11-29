import Lean
import BinarySearch.Spec
import BinarySearch.MidInside
import BinarySearch.FoundIsRight
import BinarySearch.MissMeansAbsent
import BinarySearch.Correct
import BinarySearch.Controls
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

run_meta badstateAudit "midInside" "BadstateFinal.midInside".toName "BinarySearch.MidInside".toName []
run_meta badstateAudit "foundIsRight" "BadstateFinal.foundIsRight".toName "BinarySearch.FoundIsRight".toName []
run_meta badstateAudit "missMeansAbsent" "BadstateFinal.missMeansAbsent".toName "BinarySearch.MissMeansAbsent".toName []
run_meta badstateAudit "correct" "BadstateFinal.correct".toName "BinarySearch.Correct".toName []
run_meta badstateAudit "orderIsNeeded" "BadstateFinal.orderIsNeeded".toName "BinarySearch.OrderIsNeeded".toName []
run_meta badstateAudit "offByOneIsCaught" "BadstateFinal.offByOneIsCaught".toName "BinarySearch.OffByOneIsCaught".toName []
