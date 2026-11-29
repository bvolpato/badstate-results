# Results of 2026-11

| Result | Kind | What it says |
| --- | --- | --- |
| [Raft, proved, and its rules taken away one by one](raft-proved-and-its-rules-taken-away-one/README.md) | proof | A Lean proof that Raft never applies two different entries at one place, for every number of servers. A model checker shows that each of twelve rules is needed, and the real raft crate keeps the promises in 720,000 random runs. |
| [The quorums that Paxos needs, exactly](the-quorums-that-paxos-needs-exactly/README.md) | proof | A Lean proof in both directions: Paxos is safe if and only if each quorum that asks in a ballot shares an acceptor with each quorum that tells in a lower ballot. For sizes, that is p + q > n. No weaker quorums work. |
| [badstate finds seven faults in badstate](badstate-finds-seven-faults-in-badstate/README.md) | self-check | A TLA+ model of the job protocol, and an independent reader of that model, found seven faults in the first versions of the controller and the worker. |
| [Binary search and merge sort, proved and explained](binary-search-and-merge-sort-proved-and-explained/README.md) | proof | Lean proofs for every array and every list, split into statements that machines check in any order, next to the 32-bit fault that stayed in the Java library for about nine years. |
| [Exactly four orderings for a lock-free queue](exactly-four-orderings-for-a-lock-free-queue/README.md) | exact-result | All 64 choices of memory orderings for a queue with one producer and one consumer, checked by a weak-memory model and by the Rust code. Four are safe, and the weakest of them is unique. |
