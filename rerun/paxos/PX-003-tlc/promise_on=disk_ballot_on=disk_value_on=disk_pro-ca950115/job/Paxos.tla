------------------------------- MODULE Paxos -------------------------------
(* Paxos for one value, with restarts. Each thing that a server must remember is on disk or only in memory.
   Messages stay in sets. They can be lost, repeated, and delayed. *)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS Acceptors, Values, MaxBallot, MaxRestarts, QAsk, QTell,
  promise_on,   \* where an acceptor keeps the highest ballot that it answered
  ballot_on,    \* where an acceptor keeps the ballot of its last vote
  value_on,     \* where an acceptor keeps the value of its last vote
  proposer_on   \* where a proposer keeps that it used a ballot

VARIABLES promise, ballot, value, answers, proposals, votes, used, restarts, act
vars == <<promise, ballot, value, answers, proposals, votes, used, restarts, act>>
View == <<promise, ballot, value, answers, proposals, votes, used, restarts>>

Ballots == 1..MaxBallot
None == "none"
Init ==
  /\ promise = [a \in Acceptors |-> 0] /\ ballot = [a \in Acceptors |-> 0] /\ value = [a \in Acceptors |-> None]
  /\ answers = {} /\ proposals = {} /\ votes = {} /\ used = {} /\ restarts = 0
  /\ act = [name |-> "Init", actor |-> "", b |-> 0, v |-> ""]
Did(name, who, b, v) == act' = [name |-> name, actor |-> who, b |-> b, v |-> v]
Proposer(b) == IF b = 1 THEN "proposer 1" ELSE IF b = 2 THEN "proposer 2" ELSE "proposer 3"

Answer(a, b) ==
  /\ promise[a] < b /\ promise' = [promise EXCEPT ![a] = b]
  /\ answers' = answers \cup {[b |-> b, a |-> a, vb |-> ballot[a], v |-> value[a]]}
  /\ UNCHANGED <<ballot, value, proposals, votes, used, restarts>> /\ Did("Answer", a, b, value[a])

(* The value of the highest vote in the answers of a quorum, or any value. *)
Allowed(b, v) == \E S \in SUBSET {m \in answers : m.b = b} :
  /\ Cardinality(S) = QAsk /\ Cardinality({m.a : m \in S}) = QAsk
  /\ \/ \A m \in S : m.v = None
     \/ \E m \in S : m.v = v /\ m.v # None /\ \A n \in S : n.vb <= m.vb
Propose(b, v) ==
  /\ b \notin used /\ [b |-> b, v |-> v] \notin proposals /\ Allowed(b, v)
  /\ used' = used \cup {b} /\ proposals' = proposals \cup {[b |-> b, v |-> v]}
  /\ UNCHANGED <<promise, ballot, value, answers, votes, restarts>> /\ Did("Propose", Proposer(b), b, v)

Accept(a) == \E p \in proposals :
  /\ promise[a] <= p.b /\ [b |-> p.b, a |-> a, v |-> p.v] \notin votes
  /\ promise' = [promise EXCEPT ![a] = p.b] /\ ballot' = [ballot EXCEPT ![a] = p.b] /\ value' = [value EXCEPT ![a] = p.v]
  /\ votes' = votes \cup {[b |-> p.b, a |-> a, v |-> p.v]}
  /\ UNCHANGED <<answers, proposals, used, restarts>> /\ Did("Accept", a, p.b, p.v)

(* A restart keeps what is on disk. *)
RestartAcceptor(a) ==
  /\ restarts < MaxRestarts /\ restarts' = restarts + 1
  /\ promise' = [promise EXCEPT ![a] = IF promise_on = "disk" THEN @ ELSE 0]
  /\ ballot' = [ballot EXCEPT ![a] = IF ballot_on = "disk" THEN @ ELSE 0]
  /\ value' = [value EXCEPT ![a] = IF value_on = "disk" THEN @ ELSE None]
  /\ UNCHANGED <<answers, proposals, votes, used>> /\ Did("Restart", a, 0, "")
RestartProposer(b) ==
  /\ restarts < MaxRestarts /\ restarts' = restarts + 1 /\ b \in used
  /\ used' = IF proposer_on = "disk" THEN used ELSE used \ {b}
  /\ UNCHANGED <<promise, ballot, value, answers, proposals, votes>> /\ Did("RestartProposer", Proposer(b), b, "")

Next ==
  \/ \E a \in Acceptors, b \in Ballots : Answer(a, b)
  \/ \E b \in Ballots, v \in Values : Propose(b, v)
  \/ \E a \in Acceptors : Accept(a) \/ RestartAcceptor(a)
  \/ \E b \in Ballots : RestartProposer(b)
Spec == Init /\ [][Next]_vars

Chosen == {v \in Values : \E b \in Ballots : Cardinality({a \in Acceptors : [b |-> b, a |-> a, v |-> v] \in votes}) >= QTell}
Agreement == Cardinality(Chosen) <= 1
=============================================================================
