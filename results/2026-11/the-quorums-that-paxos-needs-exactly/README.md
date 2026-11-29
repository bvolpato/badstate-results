# The quorums that Paxos needs, exactly

A Lean proof in both directions: Paxos is safe if and only if each quorum that asks in a ballot shares an acceptor with each quorum that tells in a lower ballot. For sizes, that is p + q > n. No weaker quorums work.

## What it means

Majorities are one choice among many. The theorem says which choices are safe, and gives a run that breaks each other one. A second result names the four facts that Paxos must write to disk. Each one is needed.

## What we learned

A proof that a condition is enough leaves open whether it is needed. The run that shows the need is short. A model check with two ballots would have called one unsafe disk choice safe. Three ballots show the fault.

## Evidence

| Claim | Verdict | Check | Strength | About | Hosts |
| --- | --- | --- | --- | --- | --- |
| paxos/PX-001 | holds | Lean proof in both directions | proved | model | 2 |
| paxos/PX-002 | holds | All 16 pairs of sizes | bounded | model | 2 |
| paxos/PX-003 | holds | All 16 choices of disk and memory | bounded | model | 2 |

### The quorums that Paxos needs, exactly

> Let each ballot have its own quorums, with at least one to ask and one to tell, and none of the second kind empty. Paxos never chooses two values if and only if each quorum that asks in a ballot shares an acceptor with each quorum that tells in a lower ballot. For n acceptors with quorums of p to ask and q to tell, that means p + q > n.

Verdict: **holds**.

- If the quorums meet, Paxos is safe. A proposal of a ballot comes with a quorum that left each lower ballot, and that voted there for nothing else.
- If they do not meet, Paxos is not safe. One ballot chooses a value with a quorum. A later ballot asks a quorum that did not see it, and chooses another value. The proof builds this run.
- So the condition is exact. It is the condition of Relaxed Paxos, and no weaker one works.
- With sizes it becomes p + q > n. Four acceptors can ask three and tell two.
- The statement about safety is not empty: Paxos can choose each value.
- A control shows that the proposer must take the highest vote. A proposer that takes any vote chooses two values with majorities.

**Lean proof in both directions** (lean).

- Bounds: None. The proof covers every set of acceptors, every quorum system, and every schedule. There are at least two values.
- Assumes: A promise and a vote are on disk before an acceptor answers.
- Assumes: A ballot has one proposer, which proposes at most one value.
- Assumes: Quorums are finite. The proof is about safety. It does not say that a value is chosen in every run.

Files: [systems/paxos](../../../systems/paxos)

### The model checker agrees with the theorem about sizes

> With four acceptors, Paxos with quorums of p acceptors to ask and q to tell is safe in the checked bounds exactly if p + q > 4. All 16 pairs are checked.

Verdict: **holds**.

- The theorem of PX-001 says which sizes are safe. The model checker looked at all 16 pairs for four acceptors, and agrees with the theorem on each.
- The six pairs with p + q up to 4 have a run that chooses two values.

**All 16 pairs of sizes** (tlc).

- Bounds: 4 acceptors, 2 values, 2 ballots, and no restart.
- Assumes: A ballot has one proposer.

Files: [systems/paxos](../../../systems/paxos)

### Paxos must write four things to disk

> If an acceptor keeps its promise, the ballot of its last vote, and the value of its last vote on disk, and a proposer keeps that it used a ballot, Paxos chooses at most one value. If any one of the four is only in memory, one restart is enough to choose two values.

Verdict: **holds**.

- Four facts must be on disk: the promise, the ballot and the value of the last vote, and that a proposer used a ballot. All 16 choices were checked, and only one is safe.
- If an acceptor forgets its promise, it votes in an old ballot after it helped a newer one.
- If a proposer forgets that it used a ballot, it can propose a second value in it.
- If an acceptor forgets only the ballot of its vote, two ballots are not enough to see the fault. Three ballots are. A check with two ballots would have called this safe.

**All 16 choices of disk and memory** (tlc).

- Bounds: 3 acceptors, majorities, 2 values, 3 ballots, and 1 restart.
- Assumes: A ballot belongs to one proposer. A proposer that forgets a ballot can use it again.
- Assumes: What is in memory is gone after a restart, and what is on disk is not.

Files: [systems/paxos](../../../systems/paxos)

## Limits

The proof is about safety and one value. A ballot has one proposer, and quorums are finite. The disk result is bounded: 3 acceptors, 3 ballots, 2 values, and 1 restart. Nothing here is about the code of a product.

## Earlier work

Candidate. That the condition is enough is known from Flexible Paxos and Relaxed Paxos, and proofs of safety exist in Ivy and for other provers. Searches on 2026-11-29 found no machine-checked proof that it is also needed. The run behind it is simple, so experts may take it for granted.
- https://arxiv.org/abs/1608.06696
- https://arxiv.org/abs/2203.03058
- https://arxiv.org/abs/1710.07191

## Check it yourself

Each script has the exact inputs and commands of one recorded run. It needs only the tools in [TOOLS.md](../../../rerun/TOOLS.md).

- [PX-001, Lean proof in both directions](../../../rerun/paxos/PX-001-lean)
- [PX-002, All 16 pairs of sizes](../../../rerun/paxos/PX-002-tlc)
- [PX-003, All 16 choices of disk and memory](../../../rerun/paxos/PX-003-tlc)

Evidence digest: `1e8f54b253717dc92c5a17a07ca9433225e8aaf303ce383e9642fb2d8a0245e0`
