# Exactly four orderings for a lock-free queue

All 64 choices of memory orderings for a queue with one producer and one consumer, checked by a weak-memory model and by the Rust code. Four are safe, and the weakest of them is unique.

## What it means

The result names each ordering that the queue needs and refutes every weaker choice. A Lean proof covers every capacity and every number of items.

## What we learned

Two independent checkers agree on every point. The proof shows why the queue works. An old value of a counter is only ever too careful.

## Evidence

| Claim | Verdict | Check | Strength | About | Hosts |
| --- | --- | --- | --- | --- | --- |
| spsc-queue/SQ-001 | holds | Weak-memory model, all 64 choices | bounded | model | 3 |
| spsc-queue/SQ-001 | holds | The Rust code under Loom, all 64 choices | bounded | code | 2 |
| spsc-queue/SQ-002 | holds | Weak-memory model with three sizes | bounded | model | 3 |
| spsc-queue/SQ-003 | holds | Lean proof for every capacity | proved | model | 3 |

### Exactly four orderings are needed

> The queue is free of data races if and only if the producer loads head with Acquire and stores tail with Release, and the consumer loads tail with Acquire and stores head with Release. The two loads of a thread's own counter can be Relaxed.

Verdict: **holds**.

- The queue has six accesses to shared counters, and each can be weak or strong. That gives 64 programs.
- Two independent checkers ran all 64. The model shares two of the six axes, because a thread always reads its own last store, and Loom tests them. A TLA+ model of weak memory and Loom on the Rust code agree on every point: 4 programs are safe and 60 have a data race.
- The four safe programs differ only in how a thread loads its own counter, so that ordering does not matter.
- Four orderings are needed. Two make a published item visible to the consumer. The other two make a freed slot visible to the producer.

**Weak-memory model, all 64 choices** (tlc).

- Bounds: 2 slots and 3 items, so one slot is used twice. All schedules and all allowed loads.
- Assumes: The memory model is release-acquire with relaxed accesses. It does not include load buffering.
- Assumes: One producer and one consumer.
- Assumes: A thread always reads its own last store. The two own loads therefore have no effect in the model, and only the Loom check tests them.

**The Rust code under Loom, all 64 choices** (cargo).

- Bounds: 2 slots and 3 items. All schedules and all allowed loads that Loom models.
- Assumes: Loom does not model load buffering, and treats SeqCst loads as Acquire.
- Assumes: One producer and one consumer.

Files: [systems/spsc-queue](../../../systems/spsc-queue)

### Items arrive in order

> With the four needed orderings, the consumer receives item 1, then item 2, and so on, and the queue never holds more items than it has slots.

Verdict: **holds**.

- With the four needed orderings, every schedule with 1, 2, or 3 slots delivers items in order.
- The control makes the danger visible. The producer writes item 1 and announces it with a Relaxed store.
- The consumer sees the announcement and reads the slot. It receives 0, the content from before the write.

**Weak-memory model with three sizes** (tlc).

- Bounds: 1 to 3 slots and 4 items. All schedules and all allowed loads. This is a safety check, and does not say that an item arrives.
- Assumes: The memory model is release-acquire with relaxed accesses. It does not include load buffering.

Files: [systems/spsc-queue](../../../systems/spsc-queue)

### Old indexes are safe for every capacity

> For every capacity above zero and every number of items, if each thread knows only an old value of the other counter that never goes back, the producer never writes a slot that is in use, and the consumer receives item 0, item 1, and so on, with no gap, no repeat, and no change.

Verdict: **holds**.

- A thread can know an old value of the other counter. The proof shows why this is safe: an old value is only ever too careful.
- The producer sees at most as much room as there is. Two items in the queue at one time never share a slot, so it never writes over an item.
- Each published item is in its slot, so the consumer receives 0, 1, 2, and so on, and skips nothing. This holds for every capacity and every number of items.
- The control replaces `<` with `<=` in the test for room. The proof then finds a run that delivers a wrong item.

**Lean proof for every capacity** (lean).

- Bounds: None. The proof covers every capacity, every number of items, and every schedule.
- Assumes: A counter that a thread loads is never ahead of the truth and never goes back.
- Assumes: A counter never overflows. A 64-bit counter needs centuries for that.
- Assumes: A published slot is fully visible. SQ-001 shows which orderings give both facts.

Files: [systems/spsc-queue](../../../systems/spsc-queue)

## Limits

One producer, one consumer, 2 slots, and 3 items for the exact result. Two of the six orderings, the loads of a thread's own counter, have no effect in the model. The Rust code tests all six. Load buffering is not in the model or in Loom. The Lean proof assumes that counters do not overflow.

## Earlier work

Known. These orderings for a ring buffer are textbook knowledge. The exhaustive table with two checkers and a proof is the contribution.
- L. Lamport, Proving the Correctness of Multiprocess Programs, IEEE TSE, 1977

## Check it yourself

Each script has the exact inputs and commands of one recorded run. It needs only the tools in [TOOLS.md](../../../rerun/TOOLS.md).

- [SQ-001, Weak-memory model, all 64 choices](../../../rerun/spsc-queue/SQ-001-tlc)
- [SQ-001, The Rust code under Loom, all 64 choices](../../../rerun/spsc-queue/SQ-001-loom)
- [SQ-002, Weak-memory model with three sizes](../../../rerun/spsc-queue/SQ-002-tlc)
- [SQ-003, Lean proof for every capacity](../../../rerun/spsc-queue/SQ-003-lean)

Evidence digest: `c50b7041637039b0828eecee40e922fd83c5ac761dcbb1f0118e9152c909802b`
