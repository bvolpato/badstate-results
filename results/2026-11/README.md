# Results of 2026-11

| Result | Kind | What it says |
| --- | --- | --- |
| [The quorums that Paxos needs, exactly](the-quorums-that-paxos-needs-exactly/README.md) | proof | A Lean proof in both directions: Paxos is safe if and only if each quorum that asks in a ballot shares an acceptor with each quorum that tells in a lower ballot. For sizes, that is p + q > n. No weaker quorums work. |
| [badstate finds seven faults in badstate](badstate-finds-seven-faults-in-badstate/README.md) | self-check | A TLA+ model of the job protocol, and an independent reader of that model, found seven faults in the first versions of the controller and the worker. |
| [Binary search and merge sort, proved and explained](binary-search-and-merge-sort-proved-and-explained/README.md) | proof | Lean proofs for every array and every list, split into statements that machines check in any order, next to the 32-bit fault that stayed in the Java library for about nine years. |
| [Exactly four orderings for a lock-free queue](exactly-four-orderings-for-a-lock-free-queue/README.md) | exact-result | All 64 choices of memory orderings for a queue with one producer and one consumer, checked by a weak-memory model and by the Rust code. Four are safe, and the weakest of them is unique. |
