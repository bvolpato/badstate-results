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

## Check them yourself

`rerun/` has a shell script for each main run, and for one run per check that must fail. A script holds the exact inputs and commands, and needs only public tools with pinned digests. Each script names the recorded verdict in its first lines. Its exit code follows the tool: TLC exits with 11 to 13 for a counterexample, and Z3 exits with 1 after `unsat`.

```sh
export LEAN=/path/to/lean-4.36.0
rerun/binary-search/BS-001-lean/assembly/run.sh
```

With badstate, the repository is a ledger:

```sh
badstate verify .                  # each file, each record, and each verdict
badstate check BS-001 --force      # run it again on your machine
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
