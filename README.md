# badstate results

<p>
  <picture>
    <source srcset="brand/logo-dark.svg" media="(prefers-color-scheme: dark)" />
    <img src="brand/logo.svg" alt="badstate" height="72" />
  </picture>
</p>

Results of badstate, a program that finds implicit invariants in code and the runs that break them. The [website](https://bvolpato.github.io/badstate-results/) shows what it does, with a live demo.

| Result | Kind | What it says |
| --- | --- | --- |
| [Exactly four orderings for a lock-free queue](results/exactly-four-orderings-for-a-lock-free-queue/README.md) | exact-result | All 64 choices of memory orderings for a queue with one producer and one consumer, checked by a weak-memory model and by the Rust code. Four are safe, and the weakest of them is unique. |
| [badstate finds seven faults in badstate](results/badstate-finds-seven-faults-in-badstate/README.md) | self-check | A TLA+ model of the job protocol, and an independent reader of that model, found seven faults in the first versions of the controller and the worker. |
| [Binary search and merge sort, proved and explained](results/binary-search-and-merge-sort-proved-and-explained/README.md) | proof | Lean proofs for every array and every list, split into statements that machines check in any order, next to the 32-bit fault that stayed in the Java library for about nine years. |

## Check them yourself

`rerun/` has a shell script for each main run, and for one run per check that must fail. A script holds the exact inputs and commands, and needs only public tools with pinned digests. Each script names the recorded verdict in its first lines. Its exit code follows the tool: TLC exits with 11 to 13 for a counterexample, and Z3 exits with 1 after `unsat`.

```sh
export LEAN=/path/to/lean-4.36.0
rerun/binary-search/BS-001-lean/assembly/run.sh
```

`systems/` is a badstate ledger. Its records are those of the recorded runs, with coarse times and with other names for runs, attempts, and sandboxes. The program is not public yet. Some comments name its files.

Each result names its bounds and assumptions. A verdict about a model is not a verdict about code. Each result has run on at least two machines, has controls with known answers, and has a reader who did not write its formal statement. The reader was an agent.

`SHA256SUMS` lists every file. The text is under [CC BY 4.0](LICENSE-TEXT.md), and the code is under the [MIT license](LICENSE).
