----------------------------- MODULE QueueTrace -----------------------------
(* Is a log of the real queue allowed by the rules? Each step reads one event. TLC reports a
   deadlock at the first event that the rules forbid. *)
EXTENDS Rules, Sequences, TraceData

CONSTANT Confirm

VARIABLES at, att, acked, jobs, act
vars == <<at, att, acked, jobs, act>>

Init == at = 1 /\ att = <<>> /\ acked = {} /\ jobs = {} /\ act = [name |-> "Init", actor |-> ""]

Ids == DOMAIN att
Known(e) == e.attempt_id \in Ids /\ att[e.attempt_id].job = e.job_id /\ att[e.attempt_id].host = e.host
Move(e, s) == att' = [att EXCEPT ![e.attempt_id].state = s] /\ UNCHANGED <<acked, jobs>>

Apply(e) ==
  CASE e.type = "Enqueue" -> jobs' = jobs \cup {e.job_id} /\ UNCHANGED <<att, acked>>
    [] e.type = "Lease" ->
         /\ e.job_id \in jobs /\ e.attempt_id \notin Ids
         /\ CanLease(att, Ids, e.job_id, e.host, Confirm)
         /\ att' = [a \in Ids \cup {e.attempt_id} |-> IF a \in Ids THEN att[a]
                     ELSE [job |-> e.job_id, host |-> e.host, state |-> "leased"]]
         /\ UNCHANGED <<acked, jobs>>
    [] e.type = "Start" -> Known(e) /\ CanStart(att[e.attempt_id].state) /\ Move(e, "running")
    [] e.type = "Record" -> Known(e) /\ CanRecord(att[e.attempt_id].state) /\ Move(e, "recorded")
    [] e.type = "Lose" -> Known(e) /\ CanLose(att[e.attempt_id].state) /\ Move(e, "lost")
    [] e.type = "Fail" -> Known(e) /\ CanFail(att[e.attempt_id].state) /\ Move(e, "failed")
    [] e.type = "Ack" ->
         /\ Known(e) /\ CanAck(att[e.attempt_id].state) /\ e.attempt_id \notin acked
         /\ acked' = acked \cup {e.attempt_id} /\ UNCHANGED <<att, jobs>>

Read ==
  /\ at <= Len(Events) /\ at' = at + 1 /\ Apply(Events[at])
  /\ act' = [name |-> Events[at].type, actor |-> Events[at].host]
Done == at > Len(Events) /\ UNCHANGED vars
Spec == Init /\ [][Read \/ Done]_vars
=============================================================================
