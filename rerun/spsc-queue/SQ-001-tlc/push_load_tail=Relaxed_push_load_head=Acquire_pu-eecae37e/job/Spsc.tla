------------------------------- MODULE Spsc -------------------------------
(* A queue for one producer (P) and one consumer (C) on a ring of N slots.

   `tail` counts published items and only P stores it. `head` counts freed slots and only C stores
   it. The slots are plain memory, so two accesses that no ordering separates are a data race.

   The memory model is release-acquire with relaxed accesses, as in C11 and Rust:
   - A load may return any store that is not older than one this thread already knows.
   - A Release store carries what its thread knows. An Acquire load receives it.
   - A Relaxed store carries nothing, and a Relaxed load receives nothing.
   The model does not let a load observe a store that comes later in its own cause.
   A thread always reads its own last store, so the orderings of own loads have no effect here.
   SLACK is 0. A control sets it to 1, so that the producer sees too much room. *)
EXTENDS Integers, Sequences

CONSTANTS N, K, SLACK, push_load_tail, push_load_head, push_store_tail,
          pop_load_head, pop_load_tail, pop_store_head

VARIABLES
  pc,       \* the next action of each thread
  stores,   \* stores["tail"] and stores["head"]: the store history of each counter
  floor,    \* the newest store of the other counter that each thread knows
  knows,    \* knows[t][u]: how many plain accesses of u are ordered before t's next access
  slot,     \* each slot: value, previous value, number of P's write, number of C's read
  count,    \* plain accesses that each thread made
  out,      \* items that C received
  race,     \* a description of a data race, or ""
  step, act \* for the trace viewer only

vars == <<pc, stores, floor, knows, slot, count, out, race, step, act>>
View == <<pc, [l \in DOMAIN stores |-> [i \in DOMAIN stores[l] |->
              [val |-> stores[l][i].val, rel |-> stores[l][i].rel]]],
          floor, knows, slot, count, out, race>>

Nothing == [P |-> 0, C |-> 0]
Max(a, b) == IF a > b THEN a ELSE b
Join(a, b) == [t \in {"P", "C"} |-> Max(a[t], b[t])]

Init ==
  /\ pc = [P |-> "load", C |-> "load"]
  /\ stores = [l \in {"tail", "head"} |-> <<[val |-> 0, rel |-> Nothing, at |-> 1]>>]
  /\ floor = [P |-> 1, C |-> 1]
  /\ knows = [t \in {"P", "C"} |-> Nothing]
  /\ slot = [i \in 0..(N - 1) |-> [val |-> 0, old |-> 0, w |-> 0, r |-> 0]]
  /\ count = [P |-> 0, C |-> 0]
  /\ out = <<>>
  /\ race = ""
  /\ step = 1
  /\ act = [name |-> "Init", actor |-> "", from |-> 0]

Published == Len(stores["tail"]) - 1   \* P reads its own last store.
Freed == Len(stores["head"]) - 1   \* C reads its own last store.

Load(t, loc, order, m) ==
  /\ floor' = [floor EXCEPT ![t] = m]
  /\ knows' = [knows EXCEPT ![t] =
       IF order = "Acquire" THEN Join(@, stores[loc][m].rel) ELSE @]

Store(t, loc, order) ==
  stores' = [stores EXCEPT ![loc] = Append(@,
    [val |-> Len(@), rel |-> IF order = "Release" THEN knows[t] ELSE Nothing, at |-> step + 1])]

Did(name, actor, from, val, idx) ==
  /\ step' = step + 1
  /\ act' = [name |-> name, actor |-> actor, from |-> from, val |-> val, slot |-> idx]

(* Producer *)
PushLoadHead ==
  /\ pc["P"] = "load" /\ Published < K
  /\ \E m \in floor["P"]..Len(stores["head"]) :
       LET h == stores["head"][m].val IN
       /\ Load("P", "head", push_load_head, m)
       /\ pc' = [pc EXCEPT !["P"] = IF Published - h < N + SLACK THEN "write" ELSE "load"]
       /\ Did("PushLoadHead", "P", stores["head"][m].at, h, 0)
  /\ UNCHANGED <<stores, slot, count, out, race>>

PushWrite ==
  /\ pc["P"] = "write"
  /\ LET i == Published % N
         n == count["P"] + 1 IN
       /\ count' = [count EXCEPT !["P"] = n]
       /\ knows' = [knows EXCEPT !["P"]["P"] = n]
       /\ slot' = [slot EXCEPT ![i] = [val |-> Published + 1, old |-> @.val, w |-> n, r |-> @.r]]
       /\ race' = IF slot[i].r > knows["P"]["C"]
                  THEN "P writes a slot that C may still be reading" ELSE race
       /\ Did("PushWrite", "P", 0, Published + 1, i)
  /\ pc' = [pc EXCEPT !["P"] = "store"]
  /\ UNCHANGED <<stores, floor, out>>

PushStoreTail ==
  /\ pc["P"] = "store"
  /\ Store("P", "tail", push_store_tail)
  /\ Did("PushStoreTail", "P", 0, Published + 1, 0)
  /\ pc' = [pc EXCEPT !["P"] = "load"]
  /\ UNCHANGED <<floor, knows, slot, count, out, race>>

(* Consumer *)
PopLoadTail ==
  /\ pc["C"] = "load" /\ Len(out) < K
  /\ \E m \in floor["C"]..Len(stores["tail"]) :
       LET t == stores["tail"][m].val IN
       /\ Load("C", "tail", pop_load_tail, m)
       /\ pc' = [pc EXCEPT !["C"] = IF Freed < t THEN "read" ELSE "load"]
       /\ Did("PopLoadTail", "C", stores["tail"][m].at, t, 0)
  /\ UNCHANGED <<stores, slot, count, out, race>>

(* If P's write is not ordered before this read, C can receive the previous content. *)
PopRead ==
  /\ pc["C"] = "read"
  /\ LET i == Freed % N
         n == count["C"] + 1
         racy == slot[i].w > knows["C"]["P"] IN
       /\ count' = [count EXCEPT !["C"] = n]
       /\ knows' = [knows EXCEPT !["C"]["C"] = n]
       /\ slot' = [slot EXCEPT ![i].r = n]
       /\ race' = IF racy THEN "C reads a slot that P may still be writing" ELSE race
       /\ \E v \in IF racy THEN {slot[i].val, slot[i].old} ELSE {slot[i].val} :
            /\ out' = Append(out, v)
            /\ Did("PopRead", "C", 0, v, i)
  /\ pc' = [pc EXCEPT !["C"] = "store"]
  /\ UNCHANGED <<stores, floor>>

PopStoreHead ==
  /\ pc["C"] = "store"
  /\ Store("C", "head", pop_store_head)
  /\ Did("PopStoreHead", "C", 0, Freed + 1, 0)
  /\ pc' = [pc EXCEPT !["C"] = "load"]
  /\ UNCHANGED <<floor, knows, slot, count, out, race>>

Next == PushLoadHead \/ PushWrite \/ PushStoreTail \/ PopLoadTail \/ PopRead \/ PopStoreHead
Spec == Init /\ [][Next]_vars

(* No two plain accesses of one slot race. *)
NoRace == race = ""
(* C receives item 1, then item 2, and so on. *)
Fifo == \A i \in DOMAIN out : out[i] = i
(* The queue holds at most N items. *)
Capacity == Published - Freed <= N
=============================================================================
