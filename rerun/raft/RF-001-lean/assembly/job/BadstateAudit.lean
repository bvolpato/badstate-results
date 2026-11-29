import Lean
import Raft.Spec
import Raft.Inv
import Raft.Timeout
import Raft.Vote
import Raft.Win
import Raft.Propose
import Raft.Accept
import Raft.Cut
import Raft.Early
import Raft.Easy
import Raft.Invariant
import Raft.Safety
import Raft.Controls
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

run_meta badstateAudit "timeout" "BadstateFinal.timeout".toName "Raft.KeepsTimeout".toName []
run_meta badstateAudit "vote" "BadstateFinal.vote".toName "Raft.KeepsVote".toName []
run_meta badstateAudit "win" "BadstateFinal.win".toName "Raft.KeepsWin".toName []
run_meta badstateAudit "propose" "BadstateFinal.propose".toName "Raft.KeepsPropose".toName []
run_meta badstateAudit "accept" "BadstateFinal.accept".toName "Raft.KeepsAccept".toName []
run_meta badstateAudit "cut" "BadstateFinal.cut".toName "Raft.KeepsCut".toName []
run_meta badstateAudit "early" "BadstateFinal.early".toName "Raft.KeepsEarly".toName []
run_meta badstateAudit "send" "BadstateFinal.send".toName "Raft.KeepsSend".toName []
run_meta badstateAudit "self" "BadstateFinal.self".toName "Raft.KeepsSelf".toName []
run_meta badstateAudit "advance" "BadstateFinal.advance".toName "Raft.KeepsAdvance".toName []
run_meta badstateAudit "newTerm" "BadstateFinal.newTerm".toName "Raft.KeepsNewTerm".toName []
run_meta badstateAudit "restart" "BadstateFinal.restart".toName "Raft.KeepsRestart".toName []
run_meta badstateAudit "invariant" "BadstateFinal.invariant".toName "Raft.Invariant".toName []
run_meta badstateAudit "electionSafety" "BadstateFinal.electionSafety".toName "Raft.ElectionSafety".toName []
run_meta badstateAudit "logMatching" "BadstateFinal.logMatching".toName "Raft.LogMatching".toName []
run_meta badstateAudit "leaderCompleteness" "BadstateFinal.leaderCompleteness".toName "Raft.LeaderCompleteness".toName []
run_meta badstateAudit "stateMachineSafety" "BadstateFinal.stateMachineSafety".toName "Raft.StateMachineSafety".toName []
run_meta badstateAudit "canCommit" "BadstateFinal.canCommit".toName "Raft.CanCommit".toName []
run_meta badstateAudit "meetingIsNeeded" "BadstateFinal.meetingIsNeeded".toName "Raft.MeetingIsNeeded".toName []
run_meta badstateAudit "ownTermIsNeeded" "BadstateFinal.ownTermIsNeeded".toName "Raft.OwnTermIsNeeded".toName []
