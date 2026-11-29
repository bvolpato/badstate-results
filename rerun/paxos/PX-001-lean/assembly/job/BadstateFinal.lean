import Paxos.Spec
import Paxos.Enough
import Paxos.Needed
import Paxos.Sizes
import Paxos.Controls

theorem BadstateFinal.meetingIsEnough : Paxos.MeetingIsEnough := Paxos.meetingIsEnough
theorem BadstateFinal.meetingIsNeeded : Paxos.MeetingIsNeeded := Paxos.meetingIsNeeded
theorem BadstateFinal.canChoose : Paxos.CanChoose := Paxos.canChoose
theorem BadstateFinal.exact : Paxos.Exact := Paxos.exact_ BadstateFinal.meetingIsEnough BadstateFinal.meetingIsNeeded
theorem BadstateFinal.sizes : Paxos.Sizes := Paxos.sizes BadstateFinal.exact
theorem BadstateFinal.highestIsNeeded : Paxos.HighestIsNeeded := Paxos.highestIsNeeded
