/-!
# The queue for any capacity, with stale indexes

A thread may know an old value of the other thread's counter. The orderings (SQ-001) guarantee only
that what it knows was true at some time and never goes back. These proofs show that this is enough.
They cover every capacity and every number of items.

Item number `k` stands for the content of the `k`-th push, so "first in, first out" means that the
consumer receives 0, 1, 2, and so on.
-/
namespace Spsc

structure State where
  /-- Items that the producer published. -/
  tail : Nat
  /-- Slots that the consumer freed. -/
  head : Nat
  /-- The value of `head` that the producer knows. -/
  seenHead : Nat
  /-- The value of `tail` that the consumer knows. -/
  seenTail : Nat
  /-- The producer wrote slot `tail` and did not publish it yet. -/
  wrote : Bool
  /-- The consumer read slot `head` and did not free it yet. -/
  took : Bool
  slots : Nat → Nat
  out : List Nat

def start : State where
  tail := 0
  head := 0
  seenHead := 0
  seenTail := 0
  wrote := false
  took := false
  slots := fun _ => 0
  out := []

/-- Put a value in one slot. -/
def put (slots : Nat → Nat) (i v : Nat) : Nat → Nat := fun j => if j = i then v else slots j

/-- One step of one thread. `room` is the test for a free slot, so that a control can weaken it. -/
inductive Step (room : Nat → Nat → Prop) (N : Nat) : State → State → Prop
  /-- The producer loads `head`. The result can be old, but not older than what it knew. -/
  | loadHead (s : State) (h : Nat) : s.seenHead ≤ h → h ≤ s.head →
      Step room N s { s with seenHead := h }
  /-- The producer writes the next slot, if what it knows leaves room. -/
  | write (s : State) : s.wrote = false → room (s.tail - s.seenHead) N →
      Step room N s { s with slots := put s.slots (s.tail % N) s.tail, wrote := true }
  /-- The producer publishes the slot. -/
  | storeTail (s : State) : s.wrote = true →
      Step room N s { s with tail := s.tail + 1, wrote := false }
  /-- The consumer loads `tail`. The result can be old, but not older than what it knew. -/
  | loadTail (s : State) (t : Nat) : s.seenTail ≤ t → t ≤ s.tail →
      Step room N s { s with seenTail := t }
  /-- The consumer reads the next slot, if what it knows says that the slot is published. -/
  | read (s : State) : s.took = false → s.head < s.seenTail →
      Step room N s { s with out := s.out ++ [s.slots (s.head % N)], took := true }
  /-- The consumer frees the slot. -/
  | storeHead (s : State) : s.took = true →
      Step room N s { s with head := s.head + 1, took := false }

/-- The states that a run can reach. -/
inductive Reach (room : Nat → Nat → Prop) (N : Nat) : State → Prop
  | start : Reach room N start
  | step (s t : State) : Reach room N s → Step room N s t → Reach room N t

/-- The correct test: there is room while fewer than `N` items are in the queue. -/
def hasRoom (used N : Nat) : Prop := used < N

/-! ## Statements -/

/-- What each thread knows is never ahead of the truth, and the queue holds at most `N` items. -/
def IndexesAreSafe : Prop :=
  ∀ (N : Nat) (s : State), 0 < N → Reach hasRoom N s →
    s.seenHead ≤ s.head ∧ s.seenTail ≤ s.tail ∧ s.head ≤ s.tail ∧ s.tail - s.head ≤ N ∧
    (s.took = true → s.head < s.tail) ∧ (s.wrote = true → s.tail - s.head < N)

/-- Two different items that are in the queue at one time never share a slot. -/
def SlotsDoNotCollide : Prop :=
  ∀ (N i j : Nat), i < j → j - i < N → i % N ≠ j % N

/-- The producer never writes a slot that holds an item the consumer did not free. -/
def NoOverwrite : Prop :=
  ∀ (N : Nat) (s : State), 0 < N → Reach hasRoom N s → s.wrote = true →
    ∀ i, s.head ≤ i → i < s.tail → i % N ≠ s.tail % N

/-- Each published item that is not free is in its slot. -/
def SlotsHoldItems : Prop :=
  ∀ (N : Nat) (s : State), 0 < N → Reach hasRoom N s →
    ∀ i, s.head ≤ i → i < s.tail → s.slots (i % N) = i

/-- The main statement: the consumer has received exactly the items before `head`, and the item that
it works on, in order. No item is skipped, repeated, or changed. -/
def Received : Prop :=
  ∀ (N : Nat) (s : State), 0 < N → Reach hasRoom N s → s.out = List.range (s.head + s.took.toNat)

/-- A consequence: the consumer receives 0, 1, 2, and so on. -/
def Fifo : Prop :=
  ∀ (N : Nat) (s : State), 0 < N → Reach hasRoom N s → s.out = List.range s.out.length

/-! ## Control -/

/-- A wrong test that allows one item too many. -/
def tooMuchRoom (used N : Nat) : Prop := used ≤ N

/-- With the wrong test, the consumer can receive a wrong item. -/
def OffByOneIsCaught : Prop :=
  ∃ s : State, Reach tooMuchRoom 1 s ∧ s.out ≠ List.range s.out.length

end Spsc
