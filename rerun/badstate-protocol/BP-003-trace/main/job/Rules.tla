------------------------------- MODULE Rules -------------------------------
(* The rules of the job queue: src/badstate/queue.py. The protocol model and the trace check share
   these rules, so a log of the real queue is compared with exactly what the model assumes. *)
EXTENDS Integers, FiniteSets

CONSTANT MaxFailures

(* An attempt: the job and the host it belongs to, and its state. *)
Active == {"leased", "running"}
Failed == {"lost", "failed"}

HostsIn(att, ids, j, states) == {att[a].host : a \in {b \in ids : att[b].job = j /\ att[b].state \in states}}
Failures(att, ids, j) == Cardinality({a \in ids : att[a].job = j /\ att[a].state \in Failed})

(* A host receives a job once, and a job goes to no more hosts than it needs. *)
CanLease(att, ids, j, h, confirm) ==
  LET taken == HostsIn(att, ids, j, Active \cup {"recorded"}) IN
  /\ h \notin taken
  /\ Cardinality(taken) < confirm
  /\ Failures(att, ids, j) < MaxFailures
CanStart(s) == s = "leased"
CanRecord(s) == s \in {"leased", "running", "lost"}
CanLose(s) == s \in Active
(* The worker reports that the runner ended without a result. That is final. *)
CanFail(s) == s \in Active \cup {"lost"}
CanAck(s) == s \in {"recorded", "failed"}
=============================================================================
