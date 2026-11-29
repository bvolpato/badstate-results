/-!
# Paxos, and the weakest quorums for it

Acceptors choose one value. Messages can be lost, repeated, and delayed without a limit: a message that
was sent stays in the state, and an acceptor can read it at any later time or never. A restart changes
nothing, because an acceptor keeps its promise and its vote on disk.

Each ballot has its own quorums. A proposer of ballot `b` needs answers from a quorum of `ask b`, and a
value is chosen in ballot `b` when a quorum of `tell b` accepted it. Majorities are one example. A ballot
has one value: its proposer never proposes two.
-/
namespace Paxos

structure State (A V : Type) where
  /-- The highest ballot that an acceptor answered. It ignores lower ballots. -/
  promise : A → Nat
  /-- The last vote of an acceptor: ballot and value. -/
  vote : A → Option (Nat × V)
  /-- Answers to a proposer: ballot, acceptor, and its last vote. -/
  answer : Nat → A → Option (Nat × V) → Prop
  /-- Proposals: ballot and value. -/
  proposal : Nat → V → Prop
  /-- Votes that acceptors sent: ballot, acceptor, and value. -/
  voted : Nat → A → V → Prop

def start (A V : Type) : State A V where
  promise := fun _ => 0
  vote := fun _ => none
  answer := fun _ _ _ => False
  proposal := fun _ _ => False
  voted := fun _ _ _ => False

/-- A quorum is a list of acceptors. -/
structure Quorums (A : Type) where
  ask : Nat → List A → Prop
  tell : Nat → List A → Prop

section
variable {A V : Type} [DecidableEq A]

def put {B : Type} (f : A → B) (a : A) (b : B) : A → B := fun x => if x = a then b else f x

/-- The value that the answers of a quorum allow: the value of the highest vote, or any value if there
is no vote. -/
def Allowed (s : State A V) (b : Nat) (q : List A) (v : V) : Prop :=
  ∃ last : A → Option (Nat × V), (∀ a, a ∈ q → s.answer b a (last a)) ∧
    ((∀ a, a ∈ q → last a = none) ∨
      ∃ a c, a ∈ q ∧ last a = some (c, v) ∧ ∀ d e w, d ∈ q → last d = some (e, w) → e ≤ c)

/-- `pick` says which values a proposer may take from the answers, so that a control can weaken it. -/
inductive Step (Q : Quorums A) (pick : State A V → Nat → List A → V → Prop) : State A V → State A V → Prop
  /-- An acceptor answers a proposer, and promises to ignore lower ballots. -/
  | answer (s : State A V) (b : Nat) (a : A) : s.promise a < b →
      Step Q pick s { s with
        promise := put s.promise a b, answer := fun c d o => s.answer c d o ∨ (c = b ∧ d = a ∧ o = s.vote a) }
  /-- A proposer proposes the value that the answers allow, once. -/
  | propose (s : State A V) (b : Nat) (q : List A) (v : V) : 0 < b → (∀ w, ¬ s.proposal b w) → Q.ask b q → pick s b q v →
      Step Q pick s { s with proposal := fun c w => s.proposal c w ∨ (c = b ∧ w = v) }
  /-- An acceptor votes for a proposal, if it promised nothing higher. -/
  | accept (s : State A V) (b : Nat) (a : A) (v : V) : s.proposal b v → s.promise a ≤ b →
      Step Q pick s { s with
        promise := put s.promise a b, vote := put s.vote a (some (b, v)),
        voted := fun c d w => s.voted c d w ∨ (c = b ∧ d = a ∧ w = v) }

/-- The states that a run can reach. -/
inductive Reach (Q : Quorums A) (pick : State A V → Nat → List A → V → Prop) : State A V → Prop
  | start : Reach Q pick (start A V)
  | step (s t : State A V) : Reach Q pick s → Step Q pick s t → Reach Q pick t

/-- A quorum accepted the value in one ballot. -/
def Chosen (Q : Quorums A) (s : State A V) (v : V) : Prop :=
  ∃ b q, 0 < b ∧ Q.tell b q ∧ ∀ a, a ∈ q → s.voted b a v

/-- No run chooses two values. -/
def Safe (V : Type) (Q : Quorums A) : Prop :=
  ∀ (s : State A V) (v w : V), Reach Q Allowed s → Chosen Q s v → Chosen Q s w → v = w

/-- The quorums that ask in a ballot meet the quorums that tell in each lower ballot. -/
def Meet (Q : Quorums A) : Prop :=
  ∀ b c p q, 0 < c → c < b → Q.ask b p → Q.tell c q → ∃ a, a ∈ p ∧ a ∈ q

/-- Each ballot after 0 has quorums, so that it can do something. No quorum is empty. -/
def Usable (Q : Quorums A) : Prop :=
  ∀ b, 0 < b → (∃ p, Q.ask b p) ∧ (∃ q, Q.tell b q) ∧ (∀ p, Q.tell b p → p ≠ [])

end

/-! ## Statements -/

/-- Quorums that meet are enough: Paxos never chooses two values. -/
def MeetingIsEnough : Prop :=
  ∀ (A V : Type) [DecidableEq A] (Q : Quorums A), Usable Q → Meet Q → Safe V Q

/-- Quorums that do not meet are too weak: some run chooses two values. -/
def MeetingIsNeeded : Prop :=
  ∀ (A V : Type) [DecidableEq A] (Q : Quorums A) (v w : V), v ≠ w → Usable Q → Safe V Q → Meet Q

/-- The statement about safety is not empty: Paxos can choose each value. -/
def CanChoose : Prop :=
  ∀ (A V : Type) [DecidableEq A] (Q : Quorums A) (v : V), Usable Q → ∃ s : State A V, Reach Q Allowed s ∧ Chosen Q s v

/-- The main statement: the condition is exact. -/
def Exact : Prop :=
  ∀ (A V : Type) [DecidableEq A] (Q : Quorums A) (v w : V), v ≠ w → Usable Q → (Safe V Q ↔ Meet Q)

/-- A consequence: with sizes `p` and `q` in each ballot, `n` acceptors are safe exactly if `p + q > n`. -/
def Sizes : Prop :=
  ∀ (n p q : Nat) (V : Type) (v w : V), v ≠ w → 0 < p → 0 < q → p ≤ n → q ≤ n →
    (Safe V (A := Fin n) ⟨fun _ l => l.Nodup ∧ l.length = p, fun _ l => l.Nodup ∧ l.length = q⟩ ↔ n < p + q)

/-! ## Control -/

/-- A wrong proposer that takes the value of any vote, and not of the highest. -/
def AnyVote {A V : Type} (s : State A V) (b : Nat) (q : List A) (v : V) : Prop :=
  ∃ last : A → Option (Nat × V), (∀ a, a ∈ q → s.answer b a (last a)) ∧
    ((∀ a, a ∈ q → last a = none) ∨ ∃ a c, a ∈ q ∧ last a = some (c, v))

/-- The quorums of two of three acceptors. -/
def majority : Quorums (Fin 3) := ⟨fun _ l => l.Nodup ∧ l.length = 2, fun _ l => l.Nodup ∧ l.length = 2⟩

/-- With majorities and the wrong proposer, a run chooses two values. -/
def HighestIsNeeded : Prop :=
  ∃ s : State (Fin 3) Bool, Reach majority AnyVote s ∧ Chosen majority s true ∧ Chosen majority s false

end Paxos
