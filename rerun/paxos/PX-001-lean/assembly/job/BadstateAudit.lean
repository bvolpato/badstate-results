import Lean
import Paxos.Spec
import Paxos.Enough
import Paxos.Needed
import Paxos.Sizes
import Paxos.Controls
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

run_meta badstateAudit "meetingIsEnough" "BadstateFinal.meetingIsEnough".toName "Paxos.MeetingIsEnough".toName []
run_meta badstateAudit "meetingIsNeeded" "BadstateFinal.meetingIsNeeded".toName "Paxos.MeetingIsNeeded".toName []
run_meta badstateAudit "canChoose" "BadstateFinal.canChoose".toName "Paxos.CanChoose".toName []
run_meta badstateAudit "exact" "BadstateFinal.exact".toName "Paxos.Exact".toName []
run_meta badstateAudit "sizes" "BadstateFinal.sizes".toName "Paxos.Sizes".toName []
run_meta badstateAudit "highestIsNeeded" "BadstateFinal.highestIsNeeded".toName "Paxos.HighestIsNeeded".toName []
