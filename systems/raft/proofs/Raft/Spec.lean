/-!
# Raft, for any number of servers

Servers elect a leader, and the leader copies its log. Messages can be lost, repeated, and delayed
without a limit: a message that was sent stays in the state, and a server can read it at any later time
or never. A server can restart at any time. It keeps its term, its vote, and its log. A write of several
entries is not one step, and neither is a cut: a follower can stop after it removed some of its entries, or
after it wrote only the first of the new ones. Entries can reach its disk before the term of their message does.

There are two families of quorums. `elect` decides elections, and `store` decides what is committed.
Majorities are one example of both.

No step reads the history variables `won`, `book`, and `ballot`. They only remember what happened, so
that statements can talk about it. What a server hands to its application is the part of its log up to its
commit number. A restart can lower that number, so the main statement compares each state with all later ones.
-/
namespace Raft

structure Entry where
  term : Nat
  val : Nat

abbrev Log := List Entry

/-- The term of entry number `i`. The first entry has number 1. There is no entry 0. -/
def termAt (l : Log) : Nat → Nat
  | 0 => 0
  | i + 1 => (l[i]?.map Entry.term).getD 0

def lastTerm (l : Log) : Nat := termAt l l.length

/-- A candidate whose log has `i` entries, the last of term `k`, can get the vote of a server with log `l`. -/
def upToDate (i k : Nat) (l : Log) : Prop := lastTerm l < k ∨ (lastTerm l = k ∧ l.length ≤ i)

/-- The old log has all the places of the new one, with the same terms. Servers compare only terms. -/
def Agrees (new old : Log) : Prop := new.map Entry.term <+: old.map Entry.term

/-- What a follower does with entries that fit: it removes its own entries only if the term of one differs. A
real follower keeps its entries before that place. `LogMatching` makes them equal to the new ones. -/
inductive Merged (old new : Log) : Log → Prop
  | keep : Agrees new old → Merged old new old
  | replace : ¬ Agrees new old → Merged old new new

/-- What the disk of a follower can hold when it stops in the middle of a message. It wrote the first of the new
entries, or it removed entries from the end of its log until `d` are left. The terms differ after `e` entries. -/
inductive Partly (old : Log) (p : Nat) (es : List Entry) : Log → Prop
  | wrote (first : List Entry) (l : Log) : first <+: es → Merged old (old.take p ++ first) l → Partly old p es l
  | cut (d e : Nat) : d < old.length → e ≤ d → e < p + es.length →
      termAt old (e + 1) ≠ termAt (old.take p ++ es) (e + 1) → Partly old p es (old.take d)

inductive Role
  | follower
  | candidate
  | leader
deriving DecidableEq

structure State (S : Type) where
  term : S → Nat
  voted : S → Option S
  log : S → Log
  role : S → Role
  /-- A server may hand the first `commit` entries to its application. -/
  commit : S → Nat
  /-- Vote requests: term, candidate, number of entries, and term of the last entry. -/
  asks : Nat → S → Nat → Nat → Prop
  /-- Votes: term, voter, candidate. -/
  grants : Nat → S → S → Prop
  /-- Entries that a leader sent: term, number and term of the entry before them, the entries, and the
  commit number of the leader. -/
  sent : Nat → Nat → Nat → List Entry → Nat → Prop
  /-- Acknowledgements: term, server, and how many entries it has. -/
  acks : Nat → S → Nat → Prop
  /-- History: the server that won a term. -/
  won : Nat → Option S
  /-- History: the log of the leader of a term. -/
  book : Nat → Log
  /-- History: the log of a voter when it voted in a term. -/
  ballot : Nat → S → Log

def start (S : Type) : State S where
  term := fun _ => 0
  voted := fun _ => none
  log := fun _ => []
  role := fun _ => .follower
  commit := fun _ => 0
  asks := fun _ _ _ _ => False
  grants := fun _ _ _ => False
  sent := fun _ _ _ _ _ => False
  acks := fun _ _ _ => False
  won := fun _ => none
  book := fun _ => []
  ballot := fun _ _ => []

def put {A B : Type} [DecidableEq A] (f : A → B) (a : A) (b : B) : A → B := fun x => if x = a then b else f x

structure Quorums (S : Type) where
  elect : (S → Prop) → Prop
  store : (S → Prop) → Prop

/-- Two election quorums share a server, and an election quorum shares a server with a storage quorum.
Two storage quorums do not need to meet. -/
def Quorums.meet {S : Type} (Q : Quorums S) : Prop :=
  (∀ p q, Q.elect p → Q.elect q → ∃ s, p s ∧ q s) ∧ (∀ p q, Q.elect p → Q.store q → ∃ s, p s ∧ q s)

section
variable {S : Type} [DecidableEq S]

/-- A leader of term `t` with log `l` may commit `m` entries: the last of them is of its own term, and a
storage quorum acknowledged them. `own` is the rule about the term, so that a control can remove it. -/
def Enough (Q : Quorums S) (own : Nat → Nat → Prop) (s : State S) (l : Log) (t m : Nat) : Prop :=
  own (termAt l m) t ∧ 0 < m ∧ m ≤ l.length ∧ ∃ q, Q.store q ∧ ∀ v, q v → ∃ n, m ≤ n ∧ s.acks t v n

/-- The leader of term `t` could commit `m` entries. It may have left since. -/
def Stored (Q : Quorums S) (own : Nat → Nat → Prop) (s : State S) (t m : Nat) : Prop :=
  Enough Q own s (s.book t) t m

inductive Step (Q : Quorums S) (own : Nat → Nat → Prop) : State S → State S → Prop
  /-- A server starts an election and votes for itself. -/
  | timeout (s : State S) (c : S) :
      Step Q own s { s with
        term := put s.term c (s.term c + 1), voted := put s.voted c (some c), role := put s.role c .candidate,
        asks := fun t d i k => s.asks t d i k ∨
          (t = s.term c + 1 ∧ d = c ∧ i = (s.log c).length ∧ k = lastTerm (s.log c)),
        grants := fun t v d => s.grants t v d ∨ (t = s.term c + 1 ∧ v = c ∧ d = c),
        ballot := fun t v => if t = s.term c + 1 ∧ v = c then s.log c else s.ballot t v }
  /-- A server votes: once per term, and only for a log that is up to date. -/
  | vote (s : State S) (v c : S) (t i k : Nat) : s.asks t c i k → s.term v ≤ t →
      (t = s.term v → s.voted v = none ∨ s.voted v = some c) → upToDate i k (s.log v) →
      Step Q own s { s with
        term := put s.term v t, voted := put s.voted v (some c),
        role := put s.role v (if t = s.term v then s.role v else .follower),
        grants := fun t' v' d => s.grants t' v' d ∨ (t' = t ∧ v' = v ∧ d = c),
        ballot := fun t' v' => if t' = t ∧ v' = v then s.log v else s.ballot t' v' }
  /-- A candidate becomes the leader. -/
  | win (s : State S) (c : S) (q : S → Prop) : s.role c = .candidate → Q.elect q →
      (∀ v, q v → s.grants (s.term c) v c) →
      Step Q own s { s with
        role := put s.role c .leader, won := put s.won (s.term c) (some c), book := put s.book (s.term c) (s.log c) }
  /-- The leader adds an entry of a client. -/
  | propose (s : State S) (c : S) (x : Nat) : s.role c = .leader →
      Step Q own s { s with
        log := put s.log c (s.log c ++ [⟨s.term c, x⟩]), book := put s.book (s.term c) (s.log c ++ [⟨s.term c, x⟩]) }
  /-- The leader sends some of its entries. -/
  | send (s : State S) (c : S) (p n : Nat) : s.role c = .leader → p ≤ (s.log c).length →
      Step Q own s { s with
        sent := fun t p' k es m => s.sent t p' k es m ∨
          (t = s.term c ∧ p' = p ∧ k = termAt (s.log c) p ∧ es = ((s.log c).drop p).take n ∧ m = s.commit c) }
  /-- A follower accepts the first entries of a message, or all of them, if they fit to its log, and says how
  far its log agrees. -/
  | accept (s : State S) (v : S) (t p k m : Nat) (all es : List Entry) (l : Log) : s.sent t p k all m → es <+: all →
      s.term v ≤ t → p ≤ (s.log v).length → termAt (s.log v) p = k → Merged (s.log v) ((s.log v).take p ++ es) l →
      Step Q own s { s with
        term := put s.term v t, voted := put s.voted v (if t = s.term v then s.voted v else none),
        role := put s.role v .follower, log := put s.log v l,
        commit := put s.commit v (max (s.commit v) (min m (p + es.length))),
        acks := fun t' v' n => s.acks t' v' n ∨ (t' = t ∧ v' = v ∧ n = p + es.length) }
  /-- A follower finds that the terms differ after `e` entries, and removes entries from the end of its log until
  `d` of them are left. With `d = e` the cut is complete. With a larger `d` it stopped in between. -/
  | cut (s : State S) (v : S) (t p k m d e : Nat) (es : List Entry) : s.sent t p k es m → s.term v ≤ t →
      p ≤ (s.log v).length → termAt (s.log v) p = k → d < (s.log v).length → e ≤ d → e < p + es.length →
      termAt (s.log v) (e + 1) ≠ termAt ((s.log v).take p ++ es) (e + 1) →
      Step Q own s { s with
        term := put s.term v t, voted := put s.voted v (if t = s.term v then s.voted v else none),
        role := put s.role v .follower, log := put s.log v ((s.log v).take d) }
  /-- A follower stops in the middle of a message, before the term of the message is on its disk. It starts again
  with its old term and vote, and with a commit number that is not larger than before. -/
  | early (s : State S) (v : S) (t p k m n : Nat) (es : List Entry) (l : Log) : s.sent t p k es m → s.term v ≤ t →
      p ≤ (s.log v).length → termAt (s.log v) p = k → Partly (s.log v) p es l → n ≤ s.commit v →
      Step Q own s
        { s with role := put s.role v .follower, log := put s.log v l, commit := put s.commit v n }
  /-- The leader counts its own log. -/
  | self (s : State S) (c : S) : s.role c = .leader →
      Step Q own s { s with
        acks := fun t v n => s.acks t v n ∨ (t = s.term c ∧ v = c ∧ n = (s.log c).length) }
  /-- The leader commits. -/
  | advance (s : State S) (c : S) (m : Nat) : s.role c = .leader → s.commit c ≤ m → Enough Q own s (s.log c) (s.term c) m →
      Step Q own s { s with commit := put s.commit c m }
  /-- A server hears of a higher term. -/
  | newTerm (s : State S) (v : S) (t : Nat) : s.term v < t →
      Step Q own s { s with
        term := put s.term v t, voted := put s.voted v none, role := put s.role v .follower }
  /-- A server restarts. Its term, its vote, and its log are on disk. Its commit number can be lower. -/
  | restart (s : State S) (v : S) (n : Nat) : n ≤ s.commit v →
      Step Q own s { s with role := put s.role v .follower, commit := put s.commit v n }

/-- The states that a run can reach. -/
inductive Reach (Q : Quorums S) (own : Nat → Nat → Prop) : State S → Prop
  | start : Reach Q own (start S)
  | step (s t : State S) : Reach Q own s → Step Q own s t → Reach Q own t

/-- The states that a run can reach after a state, with that state itself. -/
inductive Later (Q : Quorums S) (own : Nat → Nat → Prop) (s : State S) : State S → Prop
  | now : Later Q own s s
  | step (t u : State S) : Later Q own s t → Step Q own t u → Later Q own s u

end

/-- The rule of Raft: a leader commits only an entry of its own term, and with it all entries before. -/
def ownTerm (k t : Nat) : Prop := k = t
/-- The wrong rule: a leader commits any entry that a quorum has. -/
def anyTerm (_ _ : Nat) : Prop := True

/-! ## Statements -/

/-- A term has at most one leader. -/
def ElectionSafety : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S), Q.meet → Reach Q ownTerm s →
    ∀ a b, s.role a = .leader → s.role b = .leader → s.term a = s.term b → a = b

/-- If two logs have an entry of one term at one place, they are equal up to that place. -/
def LogMatching : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S), Q.meet → Reach Q ownTerm s →
    ∀ a b i, i < (s.log a).length → i < (s.log b).length → termAt (s.log a) (i + 1) = termAt (s.log b) (i + 1) →
      (s.log a).take (i + 1) = (s.log b).take (i + 1)

/-- What the leader of a term may commit is in the log of every leader of a later term. -/
def LeaderCompleteness : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s : State S), Q.meet → Reach Q ownTerm s →
    ∀ t t' m, Stored Q ownTerm s t m → t < t' → s.won t' ≠ none → (s.book t).take m <+: s.book t'

/-- The main statement: two servers never hand different entries to their applications at one place. One of
them can do it now and the other one at any later time, after any restarts. They can be the same server. -/
def StateMachineSafety : Prop :=
  ∀ (S : Type) [DecidableEq S] (Q : Quorums S) (s t : State S), Q.meet → Reach Q ownTerm s → Later Q ownTerm s t →
    ∀ a b i, i < s.commit a → i < t.commit b →
      i < (s.log a).length ∧ i < (t.log b).length ∧ (s.log a)[i]? = (t.log b)[i]?

/-! ## Controls -/

/-- Without a shared server, two leaders of one term commit different entries. -/
def MeetingIsNeeded : Prop :=
  ∃ (Q : Quorums Bool) (s : State Bool), Reach Q ownTerm s ∧
    ∃ a b, 0 < s.commit a ∧ 0 < s.commit b ∧ (s.log a)[0]?.map Entry.val ≠ (s.log b)[0]?.map Entry.val

/-- The majorities of three servers. -/
def majority : Quorums (Fin 3) where
  elect := fun q => ∃ a b, a ≠ b ∧ q a ∧ q b
  store := fun q => ∃ a b, a ≠ b ∧ q a ∧ q b

/-- The statement about safety is not empty: with majorities and all rules, a leader and a follower commit. -/
def CanCommit : Prop :=
  ∃ s : State (Fin 3), Reach majority ownTerm s ∧ 0 < s.commit 0 ∧ 0 < s.commit 1

/-- With majorities and without the rule about the own term, a committed entry is replaced. -/
def OwnTermIsNeeded : Prop :=
  majority.meet ∧ ∃ s : State (Fin 3), Reach majority anyTerm s ∧
    ∃ a b, 0 < s.commit a ∧ 0 < s.commit b ∧ (s.log a)[0]?.map Entry.val ≠ (s.log b)[0]?.map Entry.val

end Raft
