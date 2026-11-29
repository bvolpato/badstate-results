import Lean
import BinarySearch.Spec
import BinarySearch.Fast
import BinarySearch.SlowSearch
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

run_meta badstateAudit "fast" "BadstateFinal.fast".toName "BinarySearch.Fast".toName []
run_meta badstateAudit "slowSearchIsCaught" "BadstateFinal.slowSearchIsCaught".toName "BinarySearch.SlowSearchIsCaught".toName []
