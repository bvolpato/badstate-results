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

theorem BadstateFinal.timeout : Raft.KeepsTimeout := Raft.keepsTimeout
theorem BadstateFinal.vote : Raft.KeepsVote := Raft.keepsVote
theorem BadstateFinal.win : Raft.KeepsWin := Raft.keepsWin
theorem BadstateFinal.propose : Raft.KeepsPropose := Raft.keepsPropose
theorem BadstateFinal.accept : Raft.KeepsAccept := Raft.keepsAccept
theorem BadstateFinal.cut : Raft.KeepsCut := Raft.keepsCut
theorem BadstateFinal.early : Raft.KeepsEarly := Raft.keepsEarly
theorem BadstateFinal.send : Raft.KeepsSend := Raft.keepsSend
theorem BadstateFinal.self : Raft.KeepsSelf := Raft.keepsSelf
theorem BadstateFinal.advance : Raft.KeepsAdvance := Raft.keepsAdvance
theorem BadstateFinal.newTerm : Raft.KeepsNewTerm := Raft.keepsNewTerm
theorem BadstateFinal.restart : Raft.KeepsRestart := Raft.keepsRestart
theorem BadstateFinal.invariant : Raft.Invariant := Raft.invariant BadstateFinal.timeout BadstateFinal.vote BadstateFinal.win BadstateFinal.propose BadstateFinal.send BadstateFinal.accept BadstateFinal.cut BadstateFinal.early BadstateFinal.self BadstateFinal.advance BadstateFinal.newTerm BadstateFinal.restart
theorem BadstateFinal.electionSafety : Raft.ElectionSafety := Raft.electionSafety BadstateFinal.invariant
theorem BadstateFinal.logMatching : Raft.LogMatching := Raft.logMatching BadstateFinal.invariant
theorem BadstateFinal.leaderCompleteness : Raft.LeaderCompleteness := Raft.leaderCompleteness BadstateFinal.invariant
theorem BadstateFinal.stateMachineSafety : Raft.StateMachineSafety := Raft.stateMachineSafety BadstateFinal.invariant
theorem BadstateFinal.canCommit : Raft.CanCommit := Raft.canCommit
theorem BadstateFinal.meetingIsNeeded : Raft.MeetingIsNeeded := Raft.meetingIsNeeded
theorem BadstateFinal.ownTermIsNeeded : Raft.OwnTermIsNeeded := Raft.ownTermIsNeeded
