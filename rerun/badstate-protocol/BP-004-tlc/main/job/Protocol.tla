------------------------------ MODULE Protocol ------------------------------
(* One controller and several hosts. docs/PROTOCOL.md describes the messages.

   The controller has a durable queue. Its memory (`watch` and `got`) is lost when it stops.
   A worker has durable files. A runner can stop without a result. *)
EXTENDS Rules, TLC

CONSTANTS Jobs, Hosts, MaxAttempts, MaxCrashes, Confirm,
  \* Each of these weakens one rule, for a control.
  ACK_EARLY,       \* the worker deletes before the record
  RECORD_TWICE,    \* the queue accepts a result twice
  FORGET_RECORDED, \* a restart ignores recorded attempts
  FORGET_DEAD,     \* a restart ignores attempts whose runner died
  FAIL_RUNNING,    \* one worker error fails every attempt of the host
  LEASE_MORE,      \* a lease does not count attempts in progress
  ASK_ONCE,        \* after an error, the controller does not ask the worker again
  DEATH_IS_A_GUESS \* a worker reports a dead runner without a look at its result

VARIABLES
  att,     \* the queue: attempt -> job, host, state
  used,    \* attempts that exist
  acked,   \* attempts whose deletion the queue knows
  writes,  \* how often a result of an attempt entered the queue
  worker,  \* files on a host: none, running, done, dead, gone
  watch,   \* attempts that the controller polls
  got,     \* results that the controller holds in memory
  up,      \* the controller is running
  ask,     \* an error happened, so the controller must ask the workers again
  late,    \* attempts whose runner died after it wrote its result
  wasted,  \* a worker deleted work that could still give a result
  crashes, act

vars == <<att, used, acked, writes, worker, watch, got, up, ask, late, wasted, crashes, act>>
View == <<att, used, acked, writes, worker, watch, got, up, ask, late, wasted, crashes>>

Ids == 1..MaxAttempts
Blank == [job |-> "", host |-> "", state |-> "none"]

Init ==
  /\ att = [a \in Ids |-> Blank] /\ used = {} /\ acked = {} /\ writes = [a \in Ids |-> 0]
  /\ worker = [a \in Ids |-> "none"] /\ watch = {} /\ got = {} /\ up = TRUE /\ ask = FALSE /\ late = {} /\ wasted = FALSE /\ crashes = 0
  /\ act = [name |-> "Init", actor |-> "", attempt |-> 0]

Did(name, actor, a) == act' = [name |-> name, actor |-> actor, attempt |-> a]
Move(a, s) == att' = [att EXCEPT ![a].state = s]

Taken(j) == HostsIn(att, used, j, IF LEASE_MORE THEN {"recorded"} ELSE Active \cup {"recorded"})
Lease(j, h) ==
  LET a == Cardinality(used) + 1 IN
  /\ up /\ a \in Ids
  /\ IF LEASE_MORE
     THEN h \notin Taken(j) /\ Cardinality(Taken(j)) < Confirm
     ELSE CanLease(att, used, j, h, Confirm)
  /\ att' = [att EXCEPT ![a] = [job |-> j, host |-> h, state |-> "leased"]]
  /\ used' = used \cup {a} /\ watch' = watch \cup {a}
  /\ UNCHANGED <<acked, writes, worker, got, up, ask, late, wasted, crashes>> /\ Did("Lease", "controller", a)
(* The worker starts an attempt once. A repeated submit changes nothing. *)
Submit(a) ==
  /\ up /\ a \in watch /\ att[a].state = "leased" /\ worker[a] = "none"
  /\ worker' = [worker EXCEPT ![a] = "running"]
  /\ UNCHANGED <<att, used, acked, writes, watch, got, up, ask, late, wasted, crashes>>
  /\ Did("Submit", "controller", a)
Start(a) ==
  /\ up /\ a \in watch /\ CanStart(att[a].state) /\ worker[a] # "none" /\ Move(a, "running")
  /\ UNCHANGED <<used, acked, writes, worker, watch, got, up, ask, late, wasted, crashes>>
  /\ Did("Start", "controller", a)
Finish(a) ==
  /\ worker[a] = "running" /\ worker' = [worker EXCEPT ![a] = "done"]
  /\ UNCHANGED <<att, used, acked, writes, watch, got, up, ask, late, wasted, crashes>>
  /\ Did("Finish", att[a].host, a)
(* A runner stops without a result. *)
Die(a) ==
  /\ worker[a] = "running" /\ crashes < MaxCrashes /\ crashes' = crashes + 1
  /\ worker' = [worker EXCEPT ![a] = "dead"]
  /\ UNCHANGED <<att, used, acked, writes, watch, got, up, ask, late, wasted>> /\ Did("Die", att[a].host, a)
(* A runner stops after it wrote its result and before it wrote its state. The worker must look at
   the result before it reports a death. *)
DieLate(a) ==
  /\ worker[a] = "running" /\ crashes < MaxCrashes /\ crashes' = crashes + 1
  /\ worker' = [worker EXCEPT ![a] = IF DEATH_IS_A_GUESS THEN "dead" ELSE "done"]
  /\ late' = late \cup {a}
  /\ UNCHANGED <<att, used, acked, writes, watch, got, up, ask, wasted>>
  /\ Did("DieLate", att[a].host, a)
Fetch(a) ==
  /\ up /\ a \in watch /\ worker[a] = "done" /\ a \notin got /\ got' = got \cup {a}
  /\ UNCHANGED <<att, used, acked, writes, worker, watch, up, ask, late, wasted, crashes>>
  /\ Did("Fetch", "controller", a)
Record(a) ==
  /\ up /\ a \in got
  /\ IF RECORD_TWICE THEN att[a].state # "failed" ELSE CanRecord(att[a].state)
  /\ Move(a, "recorded") /\ writes' = [writes EXCEPT ![a] = @ + 1]
  /\ UNCHANGED <<used, acked, worker, watch, got, up, ask, late, wasted, crashes>>
  /\ Did("Record", "controller", a)
(* The worker reports a runner that ended without a result. *)
Fail(a) ==
  /\ up /\ a \in watch /\ worker[a] = "dead" /\ CanFail(att[a].state) /\ Move(a, "failed")
  /\ UNCHANGED <<used, acked, writes, worker, watch, got, up, ask, late, wasted, crashes>>
  /\ Did("Fail", "controller", a)
(* The worker answers with an error, for example because its disk is full. *)
Error(a) ==
  /\ up /\ a \in watch /\ CanLose(att[a].state) /\ crashes < MaxCrashes /\ crashes' = crashes + 1
  /\ IF FAIL_RUNNING THEN Move(a, "failed") /\ UNCHANGED watch
     ELSE /\ att[a].state = "leased" /\ a \notin got   \* A fetched result is recorded in the same call.
          /\ Move(a, "lost") /\ watch' = watch \ {a}
  /\ ask' = TRUE
  /\ UNCHANGED <<used, acked, writes, worker, got, up, late, wasted>> /\ Did("Error", "controller", a)
(* The worker deletes an attempt after the queue has finished with it. *)
Delete(a) ==
  /\ up /\ a \in watch /\ worker[a] \in {"running", "done", "dead"}
  /\ CanAck(att[a].state) \/ (ACK_EARLY /\ a \in got)
  /\ worker' = [worker EXCEPT ![a] = "gone"]
  /\ wasted' = (wasted \/ (att[a].state # "recorded" /\ (worker[a] \in {"running", "done"} \/ a \in late)))
  /\ UNCHANGED <<att, used, acked, writes, watch, got, up, ask, late, crashes>>
  /\ Did("Delete", att[a].host, a)
Ack(a) ==
  /\ up /\ a \in watch /\ CanAck(att[a].state) /\ worker[a] = "gone" /\ a \notin acked
  /\ acked' = acked \cup {a} /\ watch' = watch \ {a} /\ got' = got \ {a}
  /\ UNCHANGED <<att, used, writes, worker, up, ask, late, wasted, crashes>> /\ Did("Ack", "controller", a)
(* The host did not answer for too long. Its attempt can still be running. *)
GiveUp(a) ==
  /\ up /\ a \in watch /\ CanLose(att[a].state) /\ a \notin got
  /\ crashes < MaxCrashes /\ crashes' = crashes + 1
  /\ Move(a, "lost") /\ watch' = watch \ {a} /\ ask' = TRUE
  /\ UNCHANGED <<used, acked, writes, worker, got, up, late, wasted>> /\ Did("GiveUp", "controller", a)
Crash ==
  /\ up /\ crashes < MaxCrashes /\ crashes' = crashes + 1
  /\ up' = FALSE /\ watch' = {} /\ got' = {} /\ ask' = FALSE
  /\ UNCHANGED <<att, used, acked, writes, worker, late, wasted>> /\ Did("Crash", "controller", 0)
(* The worker does not answer a request to delete. The controller no longer polls the attempt. *)
Drop(a) ==
  /\ up /\ a \in watch /\ CanAck(att[a].state) /\ crashes < MaxCrashes /\ crashes' = crashes + 1
  /\ watch' = watch \ {a} /\ ask' = TRUE
  /\ UNCHANGED <<att, used, acked, writes, worker, got, up, late, wasted>>
  /\ Did("Drop", "controller", a)

(* What Controller._reconcile does with the attempts of a worker. *)
Open == {a \in used : a \notin acked /\ att[a].state \in {"leased", "running", "lost"}}
Saved == {a \in used : a \notin acked /\ att[a].state \in {"recorded", "failed"}}
Adopted == {a \in Open : worker[a] \in {"running", "done"}}
           \cup (IF FORGET_DEAD THEN {} ELSE {a \in Open : worker[a] = "dead"})
           \cup (IF FORGET_RECORDED THEN {} ELSE Saved)
(* After an error, the controller asks the worker again. No attempt waits for its submit then. *)
Ask ==
  /\ up /\ ask /\ ~ASK_ONCE /\ ask' = FALSE
  /\ \A a \in watch : ~(att[a].state = "leased" /\ worker[a] = "none")
  /\ watch' = watch \cup Adopted
  /\ UNCHANGED <<att, used, acked, writes, worker, got, up, late, wasted, crashes>>
  /\ Did("Ask", "controller", 0)
(* A new controller asks each worker what it has. *)
Restart ==
  /\ ~up /\ up' = TRUE
  /\ LET absent == {a \in Open : worker[a] \in {"none", "gone"} /\ att[a].state # "lost"} IN
       att' = [a \in Ids |-> IF a \in absent THEN [att[a] EXCEPT !.state = "lost"] ELSE att[a]]
  /\ watch' = Adopted
  /\ UNCHANGED <<used, acked, writes, worker, got, ask, late, wasted, crashes>>
  /\ Did("Restart", "controller", 0)

Step(a) == Submit(a) \/ Start(a) \/ Finish(a) \/ Fetch(a) \/ Record(a) \/ Fail(a) \/ Delete(a) \/ Ack(a)
Next ==
  \/ \E j \in Jobs, h \in Hosts : Lease(j, h)
  \/ \E a \in Ids : Step(a) \/ Die(a) \/ DieLate(a) \/ GiveUp(a) \/ Error(a) \/ Drop(a)
  \/ Crash \/ Restart \/ Ask

(* Progress needs a controller that restarts, and steps that are not delayed without end. *)
Fairness ==
  /\ WF_vars(Restart) /\ WF_vars(Ask)
  /\ \A j \in Jobs, h \in Hosts : WF_vars(Lease(j, h))
  /\ \A a \in Ids : WF_vars(Submit(a)) /\ WF_vars(Start(a)) /\ WF_vars(Finish(a)) /\ WF_vars(Fetch(a))
                    /\ WF_vars(Record(a)) /\ WF_vars(Fail(a)) /\ WF_vars(Delete(a)) /\ WF_vars(Ack(a))
Spec == Init /\ [][Next]_vars /\ Fairness

(* A result enters the queue at most once. *)
RecordedOnce == \A a \in Ids : writes[a] <= 1
(* A worker deletes no running attempt and no result that the queue does not have. *)
NothingIsLost == ~wasted
(* The queue never counts a job as active on more hosts than it needs. *)
NotTooMany == \A j \in Jobs : Cardinality(HostsIn(att, used, j, Active)) <= Confirm
(* Two results of one job come from two hosts. This is BP-004, and it is false. *)
HostsDiffer == \A a, b \in used :
  a # b /\ att[a].job = att[b].job /\ att[a].state = "recorded" /\ att[b].state = "recorded"
    => att[a].host # att[b].host

(* Each job gets results from enough hosts, or fails as often as the limit. *)
JobsEnd == \A j \in Jobs :
  <>(\/ Cardinality(HostsIn(att, used, j, {"recorded"})) >= Confirm
     \/ Failures(att, used, j) >= MaxFailures)
(* A worker does not keep files of an attempt that the queue has finished with. *)
FilesGo == \A a \in Ids :
  (a \in used /\ CanAck(att[a].state)) ~> (worker[a] = "gone" /\ a \in acked)
=============================================================================
