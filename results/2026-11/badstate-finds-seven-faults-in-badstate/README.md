# badstate finds seven faults in badstate

A TLA+ model of the job protocol, and an independent reader of that model, found seven faults in the first versions of the controller and the worker.

## What it means

A restart forgot recorded attempts. A restart forgot attempts whose runner had died. One worker error failed every attempt of a host. A deletion that got no answer was not tried again. A runner that died after its result looked dead without one. A signal after a result turned it into a failure. A deletion that failed looked complete. Each of these has a test in the program. Logs of real runs, with killed processes, follow the rules of the model.

## What we learned

The first model was kinder than the code, and hid faults. A reader who did not write it saw that. A model needs a reader, and a log of the real program.

## Evidence

| Claim | Verdict | Check | Strength | About | Hosts |
| --- | --- | --- | --- | --- | --- |
| badstate-protocol/BP-001 | holds | Every schedule with crashes | bounded | validated-model | 2 |
| badstate-protocol/BP-002 | holds | Progress under fairness | bounded | validated-model | 2 |
| badstate-protocol/BP-003 | holds | A log of a real run on several hosts | sampled | code | 2 |
| badstate-protocol/BP-003 | holds | A log of a run with a killed controller, a dead runner, and a late result | sampled | code | 2 |
| badstate-protocol/BP-004 | refuted | A late result from a lost host | bounded | model | 3 |

### No result is lost or counted twice

> Each result enters the queue at most once, a worker deletes no running attempt and no result that the queue does not have, and the queue never counts a job as active on more hosts than it needs.

Verdict: **holds**.

- The protocol model covers a controller that stops, a runner that dies, a host that disappears and returns, and a worker that answers with an error.
- An independent reader found a real fault in the first controller. One worker error marked every attempt of the host as failed.
- The worker then deleted an attempt that still ran. The model now has this step, and a regression test fails on the old code.
- A second reading found a smaller gap. A runner could die between two writes, with its result on disk, and the worker reported a death without a look at the result.
- If the worker deletes files before the controller records the result, a crash loses the result.
- If the queue accepts a result twice, one run counts as two.
- If a lease does not count attempts in progress, a job goes to too many hosts.
- The rules in this model are the rules that logs of the real queue follow.

**Every schedule with crashes** (tlc).

- Bounds: 1 job, 3 hosts, 2 confirmations, 4 attempts, and 2 faults. A fault is a controller crash, a dead runner, a runner that dies after its result, a lost host, a worker error, or a deletion that gets no answer.
- Assumes: The queue is durable. A transaction that returned is on disk.
- Assumes: The disk of a host keeps its files.
- Assumes: A worker reports a death only if the process is certainly gone, and a failure only if no result exists. Tests cover a killed runner, a death and a signal after the result, and a failed probe.
- Assumes: A worker error gives up only attempts that the queue does not know as running.

Files: [systems/badstate-protocol](../../../systems/badstate-protocol)

### Every job ends, and files do not stay

> If a controller that stopped always starts again, faults end, and no step waits without end, then each job gets results from enough hosts or fails as often as the limit, and each worker deletes the files of every attempt that the queue has finished with.

Verdict: **holds**.

- The first controller had two faults after a restart. It looked only at some of the attempts that its predecessor left.
- In this trace a runner dies, and the controller stops before it notices. The new controller ignores the attempt, so the job never ends.
- The second fault concerned attempts that the queue had finished with. Their deletion never ended.
- TLC found the second fault. The first version of the model hid the first fault, because it was kinder than the code. A reader found that.
- The second version still had a gap. If a worker did not answer a request to delete, the same controller never asked again.
- With all repairs, every job ends and every finished attempt is deleted.

**Progress under fairness** (tlc).

- Bounds: 1 job, 2 hosts, 1 confirmation, 4 attempts, a limit of 2 failures, and 2 faults of any kind.
- Assumes: A controller that stopped always starts again. Faults end at some time.
- Assumes: A worker reports a deletion only when the files are gone, and the controller asks again about the others. A test checks the worker.
- Assumes: Enough hosts can run the job. Without them, the real controller returns and the job stays open.

Files: [systems/badstate-protocol](../../../systems/badstate-protocol)

### The real queue follows the rules of the model

> Every event that the real queue logged in two runs is allowed by the rules that the protocol model uses.

Verdict: **holds**.

- The first log has 1,539 events from a real run on seven hosts. The rules of the model explain each one.
- The second log has 378 events from a run with injected faults. A signal killed the controller and one runner, and the queue gave up one attempt.
- A new controller adopted the running attempts, marked the dead one as failed, and counted the late result of the attempt that was given up.
- Damaged copies of both logs are rejected, so the check can see a wrong order, a repeated record, a missing lease, and an attempt that fails twice.

**A log of a real run on several hosts** (trace).

- Bounds: One log of one real run on seven hosts without a fault. The log names the code that wrote it.

**A log of a run with a killed controller, a dead runner, and a late result** (trace).

- Bounds: One log of one real run on three hosts. The controller and one runner were killed, the late result of an attempt that was given up counted, and a new controller finished.

Files: [systems/badstate-protocol](../../../systems/badstate-protocol)

### Two results of one job come from two hosts

> If the queue holds two results of one job, the results come from two different hosts.

Verdict: **refuted**. This sentence is false.

- This was our own assumption, and it is false. A host that looked lost can return with a late result after it ran the job again.
- The code is safe because it counts different hosts and not results. The claim stays here as a warning for a later change.

**A late result from a lost host** (tlc).

- Bounds: 1 job, 2 hosts, 2 confirmations, 4 attempts, and 2 faults of any kind.

The run that breaks it:

1. The start.
2. The queue gives attempt 1 to a host.
3. The worker starts attempt 1.
4. The host finishes attempt 1. The result is in its files.
5. The host does not answer. The queue marks attempt 1 as lost.
6. The queue gives attempt 2 to a host.
7. The worker starts attempt 2.
8. The host finishes attempt 2. The result is in its files.
9. The controller copies the result of attempt 2 into memory.
10. The queue stores the result of attempt 2.
11. The controller asks the worker again what it has.
12. The controller copies the result of attempt 1 into memory.
13. The queue stores the result of attempt 1.

Files: [systems/badstate-protocol](../../../systems/badstate-protocol)

## Limits

The model has 1 job, 2 or 3 hosts, 4 attempts, and 2 faults. Five of the seven faults are controls of the model. The signal and the failed deletion are covered by tests and by assumptions. Three small gaps are known. A directory that nobody can list blocks the deletion of its attempt. Such an attempt keeps its host active. A run can return early after it lost a host, with a job left open. The program and its tests are not public yet.

## Earlier work

Known. Model checking a job queue is common practice.

## Check it yourself

Each script has the exact inputs and commands of one recorded run. It needs only the tools in [TOOLS.md](../../../rerun/TOOLS.md).

- [BP-001, Every schedule with crashes](../../../rerun/badstate-protocol/BP-001-tlc)
- [BP-002, Progress under fairness](../../../rerun/badstate-protocol/BP-002-tlc)
- [BP-003, A log of a real run on several hosts](../../../rerun/badstate-protocol/BP-003-trace)
- [BP-003, A log of a run with a killed controller, a dead runner, and a late result](../../../rerun/badstate-protocol/BP-003-crash)
- [BP-004, A late result from a lost host](../../../rerun/badstate-protocol/BP-004-tlc)

Evidence digest: `6cbbd3a8f00cbc935485f70138c21e6b3ebbf8f0f079cd3816ff7ad9a670acd8`
