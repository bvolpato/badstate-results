import Raft.Spec
namespace Raft

section
variable {S : Type} [DecidableEq S]

/-! The steps as functions, so that a run is a list of definitions. -/

def timeout (s : State S) (c : S) : State S := { s with
  term := put s.term c (s.term c + 1), voted := put s.voted c (some c), role := put s.role c .candidate,
  asks := fun t d i k => s.asks t d i k ∨
    (t = s.term c + 1 ∧ d = c ∧ i = (s.log c).length ∧ k = lastTerm (s.log c)),
  grants := fun t v d => s.grants t v d ∨ (t = s.term c + 1 ∧ v = c ∧ d = c),
  ballot := fun t v => if t = s.term c + 1 ∧ v = c then s.log c else s.ballot t v }

def vote (s : State S) (v c : S) (t : Nat) : State S := { s with
  term := put s.term v t, voted := put s.voted v (some c),
  role := put s.role v (if t = s.term v then s.role v else .follower),
  grants := fun t' v' d => s.grants t' v' d ∨ (t' = t ∧ v' = v ∧ d = c),
  ballot := fun t' v' => if t' = t ∧ v' = v then s.log v else s.ballot t' v' }

def win (s : State S) (c : S) : State S := { s with
  role := put s.role c .leader, won := put s.won (s.term c) (some c), book := put s.book (s.term c) (s.log c) }

def propose (s : State S) (c : S) (x : Nat) : State S := { s with
  log := put s.log c (s.log c ++ [⟨s.term c, x⟩]), book := put s.book (s.term c) (s.log c ++ [⟨s.term c, x⟩]) }

def send (s : State S) (c : S) (p n : Nat) : State S := { s with
  sent := fun t p' k es m => s.sent t p' k es m ∨
    (t = s.term c ∧ p' = p ∧ k = termAt (s.log c) p ∧ es = ((s.log c).drop p).take n ∧ m = s.commit c) }

def accept (s : State S) (v : S) (t p m : Nat) (es : List Entry) (l : Log) : State S := { s with
  term := put s.term v t, voted := put s.voted v (if t = s.term v then s.voted v else none),
  role := put s.role v .follower, log := put s.log v l,
  commit := put s.commit v (max (s.commit v) (min m (p + es.length))),
  acks := fun t' v' n => s.acks t' v' n ∨ (t' = t ∧ v' = v ∧ n = p + es.length) }

def count (s : State S) (c : S) : State S := { s with
  acks := fun t v n => s.acks t v n ∨ (t = s.term c ∧ v = c ∧ n = (s.log c).length) }

def advance (s : State S) (c : S) (m : Nat) : State S := { s with commit := put s.commit c m }

end

/-! Two servers that are each a quorum of their own. -/

def alone : Quorums Bool := ⟨fun q => q true ∨ q false, fun q => q true ∨ q false⟩

def a1 := timeout (start Bool) true
def a2 := win a1 true
def a3 := propose a2 true 5
def a4 := count a3 true
def a5 := advance a4 true 1
def a6 := timeout a5 false
def a7 := win a6 false
def a8 := propose a7 false 7
def a9 := count a8 false
def a10 := advance a9 false 1

theorem meetingIsNeeded : MeetingIsNeeded := by
  have r1 : Reach alone ownTerm a1 := .step _ _ .start (.timeout _ true)
  have r2 : Reach alone ownTerm a2 := .step _ _ r1 (.win _ true (fun v => v = true) rfl (.inl rfl)
    (fun v h => by subst h; exact .inr ⟨rfl, rfl, rfl⟩))
  have r3 : Reach alone ownTerm a3 := .step _ _ r2 (.propose _ true 5 rfl)
  have r4 : Reach alone ownTerm a4 := .step _ _ r3 (.self _ true rfl)
  have r5 : Reach alone ownTerm a5 := .step _ _ r4 (.advance _ true 1 rfl (by decide)
    ⟨rfl, by decide, by decide, fun v => v = true, .inl rfl,
      fun v h => by subst h; exact ⟨1, by decide, .inr ⟨rfl, rfl, rfl⟩⟩⟩)
  have r6 : Reach alone ownTerm a6 := .step _ _ r5 (.timeout _ false)
  have r7 : Reach alone ownTerm a7 := .step _ _ r6 (.win _ false (fun v => v = false) rfl (.inr rfl)
    (fun v h => by subst h; exact .inr ⟨rfl, rfl, rfl⟩))
  have r8 : Reach alone ownTerm a8 := .step _ _ r7 (.propose _ false 7 rfl)
  have r9 : Reach alone ownTerm a9 := .step _ _ r8 (.self _ false rfl)
  have r10 : Reach alone ownTerm a10 := .step _ _ r9 (.advance _ false 1 rfl (by decide)
    ⟨rfl, by decide, by decide, fun v => v = false, .inr rfl,
      fun v h => by subst h; exact ⟨1, by decide, .inr ⟨rfl, rfl, rfl⟩⟩⟩)
  refine ⟨alone, a10, r10, true, false, by decide, by decide, ?_⟩
  show some 5 ≠ some 7
  decide

/-! Three servers with majorities, and the run of Figure 8 of the Raft paper. Server 0 leads term 1 and
adds an entry that no other server gets. Server 2 leads term 2 and adds another one. Server 0 leads term 3,
copies its old entry to server 1, and commits it. Server 2 then wins term 4, because its entry is newer, and
replaces the committed entry. -/

def b1 := timeout (start (Fin 3)) 0
def b2 := vote b1 1 0 1
def b3 := win b2 0
def b4 := propose b3 0 5
def b5 := timeout b4 2
def b6 := timeout b5 2
def b7 := vote b6 1 2 2
def b8 := win b7 2
def b9 := propose b8 2 9
def b10 := timeout b9 0
def b11 := timeout b10 0
def b12 := vote b11 1 0 3
def b13 := win b12 0
def b14 := send b13 0 0 1
def b15 := accept b14 1 3 0 0 [⟨1, 5⟩] [⟨1, 5⟩]
def b16 := count b15 0
def b17 := advance b16 0 1
def b18 := timeout b17 2
def b19 := timeout b18 2
def b20 := vote b19 1 2 4
def b21 := win b20 2
def b22 := send b21 2 0 1
def b23 := accept b22 1 4 0 0 [⟨2, 9⟩] [⟨2, 9⟩]
def b24 := count b23 2
def b25 := advance b24 2 1

/-! The same start, with the own rule: the leader of term 1 copies its entry and commits it, and the follower hears of it. -/

def c5 := send b4 0 0 1
def c6 := accept c5 1 1 0 0 [⟨1, 5⟩] [⟨1, 5⟩]
def c7 := count c6 0
def c8 := advance c7 0 1
def c9 := send c8 0 1 0
def c10 := accept c9 1 1 1 1 [] [⟨1, 5⟩]

theorem canCommit : CanCommit := by
  have r1 : Reach majority ownTerm b1 := .step _ _ .start (.timeout _ 0)
  have r2 : Reach majority ownTerm b2 := .step _ _ r1
    (.vote _ 1 0 1 0 0 (.inr ⟨rfl, rfl, rfl, rfl⟩) (by decide) (fun h => absurd h (by decide)) (.inr ⟨rfl, by decide⟩))
  have r3 : Reach majority ownTerm b3 := .step _ _ r2 (.win _ 0 (fun v => v = 0 ∨ v = 1) rfl ⟨0, 1, by decide, .inl rfl, .inr rfl⟩
    (fun v h => by
      rcases h with rfl | rfl
      · exact .inl (.inr ⟨rfl, rfl, rfl⟩)
      · exact .inr ⟨rfl, rfl, rfl⟩))
  have r4 : Reach majority ownTerm b4 := .step _ _ r3 (.propose _ 0 5 rfl)
  have r5 : Reach majority ownTerm c5 := .step _ _ r4 (.send _ 0 0 1 rfl (by decide))
  have r6 : Reach majority ownTerm c6 := .step _ _ r5
    (.accept _ 1 1 0 0 0 [⟨1, 5⟩] [⟨1, 5⟩] [⟨1, 5⟩] (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) (List.prefix_refl _) (by decide) (by decide) rfl
      (.replace (fun h => absurd h.length_le (by decide))))
  have r7 : Reach majority ownTerm c7 := .step _ _ r6 (.self _ 0 rfl)
  have r8 : Reach majority ownTerm c8 := .step _ _ r7 (.advance _ 0 1 rfl (by decide)
    ⟨rfl, by decide, by decide, fun v => v = 0 ∨ v = 1, ⟨0, 1, by decide, .inl rfl, .inr rfl⟩,
      fun v h => by
        rcases h with rfl | rfl
        · exact ⟨1, by decide, .inr ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨1, by decide, .inl (.inr ⟨rfl, rfl, rfl⟩)⟩⟩)
  have r9 : Reach majority ownTerm c9 := .step _ _ r8 (.send _ 0 1 0 rfl (by decide))
  have r10 : Reach majority ownTerm c10 := .step _ _ r9
    (.accept _ 1 1 1 1 1 [] [] [⟨1, 5⟩] (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) (List.prefix_refl _) (by decide) (by decide) rfl
      (.keep (List.prefix_refl _)))
  exact ⟨c10, r10, by decide, by decide⟩

theorem ownTermIsNeeded : OwnTermIsNeeded := by
  refine ⟨?_, ?_⟩
  · -- Two majorities of three servers share a server.
    have pick : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → a = c ∨ a = d ∨ b = c ∨ b = d := by decide
    constructor <;>
    · rintro p q ⟨a, b, ab, pa, pb⟩ ⟨c, d, cd, qc, qd⟩
      rcases pick a b c d ab cd with rfl | rfl | rfl | rfl
      · exact ⟨_, pa, qc⟩
      · exact ⟨_, pa, qd⟩
      · exact ⟨_, pb, qc⟩
      · exact ⟨_, pb, qd⟩
  have r1 : Reach majority anyTerm b1 := .step _ _ .start (.timeout _ 0)
  have r2 : Reach majority anyTerm b2 := .step _ _ r1
    (.vote _ 1 0 1 0 0 (.inr ⟨rfl, rfl, rfl, rfl⟩) (by decide) (fun h => absurd h (by decide)) (.inr ⟨rfl, by decide⟩))
  have r3 : Reach majority anyTerm b3 := .step _ _ r2 (.win _ 0 (fun v => v = 0 ∨ v = 1) rfl ⟨0, 1, by decide, .inl rfl, .inr rfl⟩
    (fun v h => by
      rcases h with rfl | rfl
      · exact .inl (.inr ⟨rfl, rfl, rfl⟩)
      · exact .inr ⟨rfl, rfl, rfl⟩))
  have r4 : Reach majority anyTerm b4 := .step _ _ r3 (.propose _ 0 5 rfl)
  have r5 : Reach majority anyTerm b5 := .step _ _ r4 (.timeout _ 2)
  have r6 : Reach majority anyTerm b6 := .step _ _ r5 (.timeout _ 2)
  have r7 : Reach majority anyTerm b7 := .step _ _ r6
    (.vote _ 1 2 2 0 0 (.inr ⟨rfl, rfl, rfl, rfl⟩) (by decide) (fun h => absurd h (by decide)) (.inr ⟨rfl, by decide⟩))
  have r8 : Reach majority anyTerm b8 := .step _ _ r7 (.win _ 2 (fun v => v = 2 ∨ v = 1) rfl ⟨2, 1, by decide, .inl rfl, .inr rfl⟩
    (fun v h => by
      rcases h with rfl | rfl
      · exact .inl (.inr ⟨rfl, rfl, rfl⟩)
      · exact .inr ⟨rfl, rfl, rfl⟩))
  have r9 : Reach majority anyTerm b9 := .step _ _ r8 (.propose _ 2 9 rfl)
  have r10 : Reach majority anyTerm b10 := .step _ _ r9 (.timeout _ 0)
  have r11 : Reach majority anyTerm b11 := .step _ _ r10 (.timeout _ 0)
  have r12 : Reach majority anyTerm b12 := .step _ _ r11
    (.vote _ 1 0 3 1 1 (.inr ⟨rfl, rfl, rfl, rfl⟩) (by decide) (fun h => absurd h (by decide)) (.inl (by decide)))
  have r13 : Reach majority anyTerm b13 := .step _ _ r12 (.win _ 0 (fun v => v = 0 ∨ v = 1) rfl ⟨0, 1, by decide, .inl rfl, .inr rfl⟩
    (fun v h => by
      rcases h with rfl | rfl
      · exact .inl (.inr ⟨rfl, rfl, rfl⟩)
      · exact .inr ⟨rfl, rfl, rfl⟩))
  have r14 : Reach majority anyTerm b14 := .step _ _ r13 (.send _ 0 0 1 rfl (by decide))
  have r15 : Reach majority anyTerm b15 := .step _ _ r14
    (.accept _ 1 3 0 0 0 [⟨1, 5⟩] [⟨1, 5⟩] [⟨1, 5⟩] (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) (List.prefix_refl _) (by decide) (by decide) rfl
      (.replace (fun h => absurd h.length_le (by decide))))
  have r16 : Reach majority anyTerm b16 := .step _ _ r15 (.self _ 0 rfl)
  have r17 : Reach majority anyTerm b17 := .step _ _ r16 (.advance _ 0 1 rfl (by decide)
    ⟨trivial, by decide, by decide, fun v => v = 0 ∨ v = 1, ⟨0, 1, by decide, .inl rfl, .inr rfl⟩,
      fun v h => by
        rcases h with rfl | rfl
        · exact ⟨1, by decide, .inr ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨1, by decide, .inl (.inr ⟨rfl, rfl, rfl⟩)⟩⟩)
  have r18 : Reach majority anyTerm b18 := .step _ _ r17 (.timeout _ 2)
  have r19 : Reach majority anyTerm b19 := .step _ _ r18 (.timeout _ 2)
  have r20 : Reach majority anyTerm b20 := .step _ _ r19
    (.vote _ 1 2 4 1 2 (.inr ⟨rfl, rfl, rfl, rfl⟩) (by decide) (fun h => absurd h (by decide)) (.inl (by decide)))
  have r21 : Reach majority anyTerm b21 := .step _ _ r20 (.win _ 2 (fun v => v = 2 ∨ v = 1) rfl ⟨2, 1, by decide, .inl rfl, .inr rfl⟩
    (fun v h => by
      rcases h with rfl | rfl
      · exact .inl (.inr ⟨rfl, rfl, rfl⟩)
      · exact .inr ⟨rfl, rfl, rfl⟩))
  have r22 : Reach majority anyTerm b22 := .step _ _ r21 (.send _ 2 0 1 rfl (by decide))
  have r23 : Reach majority anyTerm b23 := .step _ _ r22
    (.accept _ 1 4 0 0 0 [⟨2, 9⟩] [⟨2, 9⟩] [⟨2, 9⟩] (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) (List.prefix_refl _) (by decide) (by decide) rfl
      (.replace (fun h => by
        have : [2] <+: [1] := h
        simp at this)))
  have r24 : Reach majority anyTerm b24 := .step _ _ r23 (.self _ 2 rfl)
  have r25 : Reach majority anyTerm b25 := .step _ _ r24 (.advance _ 2 1 rfl (by decide)
    ⟨trivial, by decide, by decide, fun v => v = 2 ∨ v = 1, ⟨2, 1, by decide, .inl rfl, .inr rfl⟩,
      fun v h => by
        rcases h with rfl | rfl
        · exact ⟨1, by decide, .inr ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨1, by decide, .inl (.inr ⟨rfl, rfl, rfl⟩)⟩⟩)
  refine ⟨b25, r25, 0, 2, by decide, by decide, ?_⟩
  show some 5 ≠ some 9
  decide

end Raft
