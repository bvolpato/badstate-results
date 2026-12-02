# badstate results

<p>
  <picture>
    <source srcset="brand/logo-dark.svg" media="(prefers-color-scheme: dark)" />
    <img src="brand/logo.svg" alt="badstate" height="72" />
  </picture>
</p>

What [badstate](https://github.com/bvolpato/badstate) found: proofs, exact results, and counterexamples in algorithms, concurrent code, and distributed systems. The [website](https://bvolpato.github.io/badstate/results/) shows each claim with its traces and proofs.

## Latest of 5

| Date | Result | Kind | What it says |
| --- | --- | --- | --- |
| 2026-11-29 | [Raft, proved, and its rules taken away one by one](results/2026-11/raft-proved-and-its-rules-taken-away-one/README.md) | proof | A Lean proof that Raft never applies two different entries at one place, for every number of servers. A model checker shows that each of twelve rules is needed, and the real raft crate keeps the promises in 720,000 random runs. |
| 2026-11-29 | [The quorums that Paxos needs, exactly](results/2026-11/the-quorums-that-paxos-needs-exactly/README.md) | proof | A Lean proof in both directions: Paxos is safe if and only if each quorum that asks in a ballot shares an acceptor with each quorum that tells in a lower ballot. For sizes, that is p + q > n. No weaker quorums work. |
| 2026-11-28 | [badstate finds seven faults in badstate](results/2026-11/badstate-finds-seven-faults-in-badstate/README.md) | self-check | A TLA+ model of the job protocol, and an independent reader of that model, found seven faults in the first versions of the controller and the worker. |
| 2026-11-28 | [Binary search and merge sort, proved and explained](results/2026-11/binary-search-and-merge-sort-proved-and-explained/README.md) | proof | Lean proofs for every array and every list, split into statements that machines check in any order, next to the 32-bit fault that stayed in the Java library for about nine years. |
| 2026-11-28 | [Exactly four orderings for a lock-free queue](results/2026-11/exactly-four-orderings-for-a-lock-free-queue/README.md) | exact-result | All 64 choices of memory orderings for a queue with one producer and one consumer, checked by a weak-memory model and by the Rust code. Four are safe, and the weakest of them is unique. |

By month: [2026-11](results/2026-11/README.md)

## Later scope notes

These [notes](scope.json) clarify the limits of the original results. Each note names the result and its digest. The published evidence stays unchanged.

### [Raft, proved, and its rules taken away one by one](results/2026-11/raft-proved-and-its-rules-taken-away-one/README.md)

RF-001 proves agreement on committed entries in a fixed-membership model. Election quorums must overlap each other and every storage quorum. Logs can differ beyond their matching prefixes. In RF-002, acknowledgments identify a term but omit the intended leader. The vote-twice, vote-lost and term-lost traces let two leaders count one reply. These traces show duplicate leadership but do not establish conflicting commits with replies directed to one leader. RF-003 sampled raft 0.7.0. Its controls detected duplicate leaders and a panic. None reported a mismatch between applied entries.

### [The quorums that Paxos needs, exactly](results/2026-11/the-quorums-that-paxos-needs-exactly/README.md)

PX-001 proves an exact condition for a single decision with at least two possible values and fixed quorum families for each ballot. Every positive ballot has at least one eligible ask quorum and one eligible tell quorum. Tell quorums cannot be empty. The size formula assumes that every group of the given size is eligible and that both sizes are between 1 and n. PX-003 allows a proposer to reuse a forgotten ballot. Only the all-durable choice preserved agreement in the 16 settings tested with three acceptors, three ballots and at most one restart. This does not require every implementation to make four separate disk writes.

### [badstate finds seven faults in badstate](results/2026-11/badstate-finds-seven-faults-in-badstate/README.md)

The seven faults are historical. Five have controls in the model. The release does not replay all seven on the original faulty code. BP-002 assumes fair scheduling and recovery. BP-003 checks queue transitions in two recorded runs. Those logs cannot establish that worker files were deleted. BP-004 shows why two records can come from one host. The queue counts distinct hosts for confirmation.

### [Binary search and merge sort, proved and explained](results/2026-11/binary-search-and-merge-sort-proved-and-explained/README.md)

BS-002 counts one probe per nonempty search window. BS-004 tests a midpoint formula with signed 32-bit arithmetic. It does not test a Java library. SO-001 and SO-003 prove properties of integer lists. Only SO-002 checks that the Python sort preserves the original order of equal keys. It covers all 3,280 arrays of length zero through seven over three keys.

### [Exactly four orderings for a lock-free queue](results/2026-11/exactly-four-orderings-for-a-lock-free-queue/README.md)

SQ-001 found four race-free combinations among 64 tested with two slots and three items. The checks exclude load buffering and do not measure performance. SQ-003 proves safety for every positive capacity in a model with visible slot writes and counters that cannot overflow. Each observed counter must stay below or equal to its actual value and never decrease. The proof does not establish these conditions for Rust at every capacity or guarantee eventual delivery.

## Check them yourself

`rerun/` has a shell script for each main run, and for one run per check that must fail. A script holds the exact inputs and commands, and needs only public tools with pinned digests. Each script names the recorded verdict in its first lines. Its exit code follows the tool: TLC exits with 11 to 13 for a counterexample, and Z3 exits with 1 after `unsat`.

```sh
export LEAN=/path/to/lean-4.36.0
rerun/binary-search/BS-001-lean/assembly/run.sh
```

With badstate, the repository is a ledger:

```sh
badstate verify .                     # Check the published files and verdicts.
badstate check BS-001 --try --force   # Replay without recording new attempts.
```

## What is here

| Path | Holds |
| --- | --- |
| `results/<month>/<name>/` | One result: its story, its limits, its evidence, and the digest of each file that it rests on |
| `systems/<name>/` | The ledger: claims, models, proofs, readings, and one record per run |
| `rerun/<system>/<check>/` | Scripts that run without badstate |
| `index.jsonl` | One line per result, for programs |

A result is one commit. It is final: it keeps the identity of each job and the digest of each file. A new result adds files, and changes no file of another result.

The records are those of the real runs, with other names for runs, attempts, and sandboxes. A record has the date of its run, and no date after the date of its result. It has no time of day. Each result has run on at least two machines, has controls with known answers, and has a reader who did not write its formal statement. The reader was an agent. A verdict about a model is not a verdict about code.

The text is under [CC BY 4.0](LICENSE-TEXT.md), and the code is under the [MIT license](LICENSE).
