-------------------------------- MODULE Raft --------------------------------
(* Raft. An entry is the term in which it was made, and the leader that made it. The servers compare only
   terms. The leader shows whether two entries of one term are the same entry. Messages stay in sets. They
   can be lost, repeated, and delayed. proofs/Raft/Spec.lean has these steps for any number of servers, and a step
   in which a server hears of a higher term.

   Each constant removes one rule, for a control. *)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS Servers, MaxTerm, MaxLog, MaxRestarts, MaxSends,
  VOTE_TWICE,      \* a server votes more than once in a term
  VOTE_ANY_LOG,    \* a server votes for a log that is not up to date
  VOTE_LOST,       \* a restart forgets the vote
  TERM_LOST,       \* a restart forgets the term
  LOG_LOST,        \* a restart forgets the log
  COMMIT_ANY_TERM, \* a leader commits an entry of an earlier term by counting
  NO_CHECK,        \* a follower does not compare the entry before the new ones
  OLD_LEADER,      \* a follower accepts entries of a leader of an earlier term
  CUT_ALWAYS,      \* a follower cuts its log after the new entries, also if nothing differs
  ACK_ALL,         \* a follower acknowledges its whole log, and not the part that it compared
  COMMIT_ALL,      \* a follower commits entries that it did not compare
  HALF             \* half of the servers are a quorum

VARIABLES term, voted, log, role, commit, asks, grants, sent, acks, restarts, done, act
vars == <<term, voted, log, role, commit, asks, grants, sent, acks, restarts, done, act>>
View == <<term, voted, log, role, commit, asks, grants, sent, acks, restarts, done>>

Nobody == "nobody"
Quorum(q) == IF HALF THEN 2 * Cardinality(q) >= Cardinality(Servers) ELSE 2 * Cardinality(q) > Cardinality(Servers)
Min(a, b) == IF a < b THEN a ELSE b
Max(a, b) == IF a > b THEN a ELSE b
TermAt(l, i) == IF i = 0 \/ i > Len(l) THEN 0 ELSE l[i].t
LastTerm(l) == TermAt(l, Len(l))
IsPrefix(a, b) == Len(a) <= Len(b) /\ \A i \in 1..Len(a) : a[i].t = b[i].t

Init ==
  /\ term = [s \in Servers |-> 0] /\ voted = [s \in Servers |-> Nobody] /\ log = [s \in Servers |-> <<>>]
  /\ role = [s \in Servers |-> "follower"] /\ commit = [s \in Servers |-> 0]
  /\ asks = {} /\ grants = {} /\ sent = {} /\ acks = {} /\ restarts = 0
  /\ done = {}      \* history: what was committed, as pairs of place and entry
  /\ act = [name |-> "Init", actor |-> "", with |-> "", n |-> 0, t |-> 0]

Did(name, s, other, n, t) == act' = [name |-> name, actor |-> s, with |-> other, n |-> n, t |-> t]
(* What a server hands to its application for the first time. *)
Hand(s, l, c) == done' = done \cup {<<i, l[i]>> : i \in (commit[s] + 1)..Min(c, Len(l))}

Timeout(s) ==
  /\ term[s] < MaxTerm
  /\ term' = [term EXCEPT ![s] = @ + 1] /\ voted' = [voted EXCEPT ![s] = s]
  /\ role' = [role EXCEPT ![s] = "candidate"]
  /\ asks' = asks \cup {[t |-> term[s] + 1, c |-> s, i |-> Len(log[s]), k |-> LastTerm(log[s])]}
  /\ grants' = grants \cup {[t |-> term[s] + 1, v |-> s, c |-> s]}
  /\ UNCHANGED <<log, commit, sent, acks, restarts, done>> /\ Did("Timeout", s, "", 0, term[s] + 1)

UpToDate(i, k, l) == LastTerm(l) < k \/ (LastTerm(l) = k /\ Len(l) <= i)
Vote(v) == \E m \in asks :
  /\ m.c # v /\ m.t >= term[v]
  /\ m.t = term[v] => VOTE_TWICE \/ voted[v] \in {Nobody, m.c}
  /\ VOTE_ANY_LOG \/ UpToDate(m.i, m.k, log[v])
  /\ [t |-> m.t, v |-> v, c |-> m.c] \notin grants
  /\ term' = [term EXCEPT ![v] = m.t] /\ voted' = [voted EXCEPT ![v] = m.c]
  /\ role' = [role EXCEPT ![v] = IF m.t = term[v] THEN @ ELSE "follower"]
  /\ grants' = grants \cup {[t |-> m.t, v |-> v, c |-> m.c]}
  /\ UNCHANGED <<log, commit, asks, sent, acks, restarts, done>> /\ Did("Vote", v, m.c, 0, m.t)

Win(s) ==
  /\ role[s] = "candidate" /\ Quorum({v \in Servers : [t |-> term[s], v |-> v, c |-> s] \in grants})
  /\ role' = [role EXCEPT ![s] = "leader"]
  /\ UNCHANGED <<term, voted, log, commit, asks, grants, sent, acks, restarts, done>> /\ Did("Win", s, "", 0, term[s])

Propose(s) ==
  /\ role[s] = "leader" /\ Len(log[s]) < MaxLog
  /\ log' = [log EXCEPT ![s] = Append(@, [t |-> term[s], by |-> s])]
  /\ UNCHANGED <<term, voted, role, commit, asks, grants, sent, acks, restarts, done>>
  /\ Did("Propose", s, "", Len(log[s]) + 1, term[s])

Send(s) == \E p \in 0..Len(log[s]), n \in 0..1 :
  LET m == [t |-> term[s], p |-> p, k |-> TermAt(log[s], p), es |-> SubSeq(log[s], p + 1, Min(p + n, Len(log[s]))), c |-> commit[s]]
  IN /\ role[s] = "leader" /\ p + n <= Len(log[s]) /\ m \notin sent /\ Cardinality(sent) < MaxSends
     /\ sent' = sent \cup {m}
     /\ UNCHANGED <<term, voted, log, role, commit, asks, grants, acks, restarts, done>> /\ Did("Send", s, "", p + n, term[s])

Accept(v) == \E m \in sent :
  LET new == SubSeq(log[v], 1, Min(m.p, Len(log[v]))) \o m.es
      merged == IF ~CUT_ALWAYS /\ IsPrefix(new, log[v]) THEN log[v] ELSE new
      upto == IF ACK_ALL THEN Len(merged) ELSE m.p + Len(m.es)
      ready == Max(commit[v], Min(m.c, IF COMMIT_ALL THEN Len(merged) ELSE m.p + Len(m.es)))
  IN /\ OLD_LEADER \/ m.t >= term[v]
     /\ ~(role[v] = "leader" /\ m.t = term[v])
     /\ NO_CHECK \/ (m.p <= Len(log[v]) /\ TermAt(log[v], m.p) = m.k)
     /\ m.p <= Len(log[v])
     /\ log' = [log EXCEPT ![v] = merged]
     /\ term' = [term EXCEPT ![v] = Max(@, m.t)]
     /\ voted' = [voted EXCEPT ![v] = IF m.t > term[v] THEN Nobody ELSE @]
     /\ role' = [role EXCEPT ![v] = "follower"]
     /\ commit' = [commit EXCEPT ![v] = Min(ready, Len(merged))] /\ Hand(v, merged, ready)
     /\ acks' = acks \cup {[t |-> m.t, v |-> v, n |-> upto]}
     /\ UNCHANGED <<asks, grants, sent, restarts>> /\ Did("Accept", v, "", m.p + Len(m.es), m.t)

Advance(s) == \E n \in (commit[s] + 1)..Len(log[s]) :
  /\ role[s] = "leader" /\ (COMMIT_ANY_TERM \/ log[s][n].t = term[s])
  /\ Quorum({s} \cup {v \in Servers : \E a \in acks : a.t = term[s] /\ a.v = v /\ a.n >= n})
  /\ commit' = [commit EXCEPT ![s] = n] /\ Hand(s, log[s], n)
  /\ UNCHANGED <<term, voted, log, role, asks, grants, sent, acks, restarts>> /\ Did("Advance", s, "", n, term[s])

Restart(s) ==
  /\ restarts < MaxRestarts /\ restarts' = restarts + 1
  /\ role' = [role EXCEPT ![s] = "follower"] /\ commit' = [commit EXCEPT ![s] = 0]
  /\ voted' = [voted EXCEPT ![s] = IF VOTE_LOST THEN Nobody ELSE @]
  /\ term' = [term EXCEPT ![s] = IF TERM_LOST THEN LastTerm(log[s]) ELSE @]
  /\ log' = [log EXCEPT ![s] = IF LOG_LOST THEN <<>> ELSE @]
  /\ UNCHANGED <<asks, grants, sent, acks, done>> /\ Did("Restart", s, "", 0, term[s])

Next == \E s \in Servers :
  Timeout(s) \/ Vote(s) \/ Win(s) \/ Propose(s) \/ Send(s) \/ Accept(s) \/ Advance(s) \/ Restart(s)
Spec == Init /\ [][Next]_vars

(* A control needs only one run, so it can search a part of the runs. Here server s2 is the only voter, and
   s1 and s3 take turns. *)
Turns == act'.name = "Vote" => act'.actor = "s2" /\ act'.with = (IF act'.t % 2 = 1 THEN "s1" ELSE "s3")

(* No two servers hand different entries to their applications at one place, now or ever. *)
Agreement == \A a, b \in done : a[1] = b[1] => a[2] = b[2]
=============================================================================
