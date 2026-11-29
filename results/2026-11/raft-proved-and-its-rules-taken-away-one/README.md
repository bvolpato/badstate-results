# Raft, proved, and its rules taken away one by one

A Lean proof that Raft never applies two different entries at one place, for every number of servers. A model checker shows that each of twelve rules is needed, and the real raft crate keeps the promises in 720,000 random runs.

## What it means

The proof covers lost, repeated, and late messages, and restarts. It needs no quorum of storage to meet another one, only the election quorums. Each control is a run that shows what goes wrong without one rule.

## What we learned

The first version of the theorem compared two servers at one moment, and a restart forgets what was applied. A reader saw that the sentence said more. The theorem now compares each moment with all later ones. Two more readers asked what a disk can hold when a server stops. The proof now covers that, also entries that arrive before their term.

## Evidence

| Claim | Verdict | Check | Strength | About | Hosts |
| --- | --- | --- | --- | --- | --- |
| raft/RF-001 | holds | Lean proof for every number of servers | proved | model | 2 |
| raft/RF-002 | holds | Two terms, two entries, and a restart | bounded | model | 2 |
| raft/RF-003 | holds | Random runs of the real crate | sampled | code | 2 |

### Raft never applies two different entries

> For every number of servers and every run, two servers never hand different entries to their applications at one place, at the same time or at different times, also after restarts, if each two election quorums share a server and each election quorum shares a server with each storage quorum. Storage quorums do not need to share a server.

Verdict: **holds**.

- A leader wins a term with a quorum of votes, and commits an entry when a quorum has it. The two quorums share a server, and that server carries the entry to the next leader.
- The proof says it without time. For each entry that a leader made, either every later leader has it, or a quorum has left that term without it, and then it can never be committed.
- A new entry of an old leader is already dead, because the quorum of the newer leader is in a later term.
- A follower cuts its log only where it differs, and it can stop after each entry that it removes or writes. What the old log and the log of the leader have in common stays.
- Entries can reach a disk before the term of their message does. A server with such an entry cannot win an election in an earlier term, because the voters of the later term have left it.
- Each step of the protocol is one proof, and machines checked them apart. Four theorems follow: one leader per term, equal logs, complete leaders, and equal applications.
- Storage quorums do not need to meet each other. Election quorums do, because a vote makes the leader of a term unique.
- Two controls give runs that break it: quorums that do not meet, and a leader that commits an entry of an earlier term. The second run is Figure 8 of the Raft paper.

**Lean proof for every number of servers** (lean).

- Bounds: None. The proof covers every number of servers, terms, entries, and messages, and every schedule.
- Assumes: The term, the vote, and the log are on disk before a server answers or sends, before it counts its own vote or its own log, and before its application gets an entry.
- Assumes: A server can write its commit number to disk as well, but only after the term and each entry that the number counts, the last one included. After a restart its number is at most the one before.
- Assumes: The term and the vote are one write, and an entry is one write. A follower first removes the entries that differ, from the end of its log, and then writes the new ones in their order. It can stop after each of these writes, also before the term of the message is on its disk.
- Assumes: A message arrives unchanged, or not at all.
- Assumes: The set of servers does not change. Snapshots and changes of membership are not covered.
- Assumes: The proof is about safety. It does not say that a leader is ever elected.

Files: [systems/raft](../../../systems/raft)

### Each of twelve rules of Raft is needed

> With all of its rules, Raft never hands two different entries to applications at one place. Without any one of twelve rules, it does.

Verdict: **holds**.

- The model has the steps of the proof of RF-001 for three servers, with whole writes.
- Each control removes one rule, and TLC finds a run in which two servers apply different entries.
- Three rules are easy to miss. A follower must acknowledge only what it compared, must commit only what it compared, and must not cut a log that does not differ.
- Term, vote, and log must survive a restart. Forgetting any one of them is enough.

**Two terms, two entries, and a restart** (tlc).

- Bounds: 3 servers, 2 terms, logs of 2 entries, at most 3 different messages of leaders, each with at most 1 entry and with heartbeats among them, and 1 restart. The controls use bounds that are enough for their run. Six use the bounds of the main run, and four use smaller ones, one of them with 2 servers. The controls commit-any-term and ack-all use 4 and 3 terms, and they look only at runs in which one server votes and two others take turns. A run with all rules at the same bounds holds.
- Assumes: The term, the vote, and the log are on disk before a server answers or sends.
- Assumes: A write happens as a whole or not at all. The proof of RF-001 covers writes that stop in between.
- Assumes: A message arrives unchanged, or not at all.
- Assumes: The set of servers does not change. Snapshots are not covered.

Files: [systems/raft](../../../systems/raft)

### The raft crate keeps the promises of Raft

> In the runs of this harness, the released raft crate 0.7.0 has at most one leader per term, all nodes apply the same entry at each place, and no node stops itself. Messages are lost, repeated, and delayed, and nodes restart with what is on their disks.

Verdict: **holds**.

- The harness drives the released crate with a network that loses, repeats, and delays messages, and with restarts that keep only the disk.
- No run broke a promise.
- Four controls break one rule each, and the harness sees all of them. One of them makes the crate stop itself, which is a fault too.

**Random runs of the real crate** (cargo).

- Bounds: Random schedules. 120,000 runs of 500 steps per point, with 3 or 5 nodes and 3 seeds.
- Assumes: The harness starts elections, so the random timer of the crate has no effect.
- Assumes: The storage of the crate in memory stands for a disk. A write happens as a whole or not at all.
- Assumes: Snapshots, changes of membership, and reads are not covered.
- Assumes: A node that restarts applies its entries again from the start.
- Assumes: The message code of raft-proto 0.7.0 is in the harness as a file, as protoc makes it.

Files: [systems/raft](../../../systems/raft)

## Limits

The proof is about safety. It assumes an order of writes: a follower removes entries that differ before it writes new ones. Snapshots and changes of membership are not covered, and neither is the election of a leader. The twelve rules are the ones that we thought of, in small bounds. The runs of the crate are random samples.

## Earlier work

Known. Verdi proved this in Rocq in 2016, and Antithesis described Lean proofs for models of two implementations in 2026. The proof here is another one, with two families of quorums, and the table of rules is the contribution.
- https://dl.acm.org/doi/10.1145/2854065.2854081
- https://antithesis.com/blog/2026/verifying-formal-models/
- https://raft.github.io/raft.pdf

## Check it yourself

Each script has the exact inputs and commands of one recorded run. It needs only the tools in [TOOLS.md](../../../rerun/TOOLS.md).

- [RF-001, Lean proof for every number of servers](../../../rerun/raft/RF-001-lean)
- [RF-002, Two terms, two entries, and a restart](../../../rerun/raft/RF-002-tlc)
- [RF-003, Random runs of the real crate](../../../rerun/raft/RF-003-rsim)

Evidence digest: `7c25bf5905a9bd7619d25704303feab2a2561feb7de21361f7d08dffcbf9158c`
