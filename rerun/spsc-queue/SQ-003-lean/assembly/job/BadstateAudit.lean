import Lean
import Spsc.Spec
import Spsc.IndexesAreSafe
import Spsc.SlotsDoNotCollide
import Spsc.NoOverwrite
import Spsc.SlotsHoldItems
import Spsc.Received
import Spsc.Fifo
import Spsc.Controls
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

run_meta badstateAudit "indexesAreSafe" "BadstateFinal.indexesAreSafe".toName "Spsc.IndexesAreSafe".toName []
run_meta badstateAudit "slotsDoNotCollide" "BadstateFinal.slotsDoNotCollide".toName "Spsc.SlotsDoNotCollide".toName []
run_meta badstateAudit "noOverwrite" "BadstateFinal.noOverwrite".toName "Spsc.NoOverwrite".toName []
run_meta badstateAudit "slotsHoldItems" "BadstateFinal.slotsHoldItems".toName "Spsc.SlotsHoldItems".toName []
run_meta badstateAudit "received" "BadstateFinal.received".toName "Spsc.Received".toName []
run_meta badstateAudit "fifo" "BadstateFinal.fifo".toName "Spsc.Fifo".toName []
run_meta badstateAudit "offByOneIsCaught" "BadstateFinal.offByOneIsCaught".toName "Spsc.OffByOneIsCaught".toName []
