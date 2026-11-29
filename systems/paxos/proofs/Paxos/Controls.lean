import Paxos.Spec
namespace Paxos

/-! Three acceptors with majorities. Acceptor 0 votes for `true` in ballot 1, and nobody else does. Ballot 2
asks the others, sees no vote, and chooses `false`. Ballot 3 asks 0 and 1. The wrong proposer takes the vote
of ballot 1, although the vote of ballot 2 is higher, and `true` is chosen too. -/

theorem mem_pair {a x y : Fin 3} (h : a ∈ [x, y]) : a = x ∨ a = y := by simpa using h

def answer (s : State (Fin 3) Bool) (b : Nat) (a : Fin 3) : State (Fin 3) Bool :=
  { s with promise := put s.promise a b, answer := fun c d o => s.answer c d o ∨ (c = b ∧ d = a ∧ o = s.vote a) }

def propose (s : State (Fin 3) Bool) (b : Nat) (v : Bool) : State (Fin 3) Bool :=
  { s with proposal := fun c w => s.proposal c w ∨ (c = b ∧ w = v) }

def accept (s : State (Fin 3) Bool) (b : Nat) (a : Fin 3) (v : Bool) : State (Fin 3) Bool :=
  { s with
    promise := put s.promise a b, vote := put s.vote a (some (b, v)),
    voted := fun c d w => s.voted c d w ∨ (c = b ∧ d = a ∧ w = v) }

def s1 := answer (start (Fin 3) Bool) 1 0
def s2 := answer s1 1 1
def s3 := propose s2 1 true
def s4 := accept s3 1 0 true
def s5 := answer s4 2 1
def s6 := answer s5 2 2
def s7 := propose s6 2 false
def s8 := accept s7 2 1 false
def s9 := accept s8 2 2 false
def s10 := answer s9 3 0
def s11 := answer s10 3 1
def s12 := propose s11 3 true
def s13 := accept s12 3 0 true
def s14 := accept s13 3 1 true

theorem highestIsNeeded : HighestIsNeeded := by
  have r1 : Reach majority AnyVote s1 := .step _ _ .start (.answer _ 1 0 (by decide))
  have r2 : Reach majority AnyVote s2 := .step _ _ r1 (.answer _ 1 1 (by decide))
  have r3 : Reach majority AnyVote s3 := .step _ _ r2 (.propose _ 1 [0, 1] true (by decide) (fun _ h => h)
    ⟨by decide, rfl⟩ ⟨fun _ => none, fun a h => by
      rcases mem_pair h with rfl | rfl
      · exact .inl (.inr ⟨rfl, rfl, rfl⟩)
      · exact .inr ⟨rfl, rfl, rfl⟩, .inl fun _ _ => rfl⟩)
  have r4 : Reach majority AnyVote s4 := .step _ _ r3 (.accept _ 1 0 true (.inr ⟨rfl, rfl⟩) (by decide))
  have r5 : Reach majority AnyVote s5 := .step _ _ r4 (.answer _ 2 1 (by decide))
  have r6 : Reach majority AnyVote s6 := .step _ _ r5 (.answer _ 2 2 (by decide))
  have r7 : Reach majority AnyVote s7 := .step _ _ r6 (.propose _ 2 [1, 2] false (by decide)
    (fun w h => by
      rcases h with h | ⟨h, _⟩
      · exact h
      · exact absurd h (by decide))
    ⟨by decide, rfl⟩ ⟨fun _ => none, fun a h => by
      rcases mem_pair h with rfl | rfl
      · exact .inl (.inr ⟨rfl, rfl, rfl⟩)
      · exact .inr ⟨rfl, rfl, rfl⟩, .inl fun _ _ => rfl⟩)
  have r8 : Reach majority AnyVote s8 := .step _ _ r7 (.accept _ 2 1 false (.inr ⟨rfl, rfl⟩) (by decide))
  have r9 : Reach majority AnyVote s9 := .step _ _ r8 (.accept _ 2 2 false (.inr ⟨rfl, rfl⟩) (by decide))
  have r10 : Reach majority AnyVote s10 := .step _ _ r9 (.answer _ 3 0 (by decide))
  have r11 : Reach majority AnyVote s11 := .step _ _ r10 (.answer _ 3 1 (by decide))
  have r12 : Reach majority AnyVote s12 := .step _ _ r11 (.propose _ 3 [0, 1] true (by decide)
    (fun w h => by
      rcases h with (h | ⟨h, _⟩) | ⟨h, _⟩
      · exact h
      · exact absurd h (by decide)
      · exact absurd h (by decide))
    ⟨by decide, rfl⟩ ⟨fun a => if a = 0 then some (1, true) else some (2, false), fun a h => by
      rcases mem_pair h with rfl | rfl
      · exact .inl (.inr ⟨rfl, rfl, rfl⟩)
      · exact .inr ⟨rfl, rfl, rfl⟩, .inr ⟨0, 1, by decide, rfl⟩⟩)
  have r13 : Reach majority AnyVote s13 := .step _ _ r12 (.accept _ 3 0 true (.inr ⟨rfl, rfl⟩) (by decide))
  have r14 : Reach majority AnyVote s14 := .step _ _ r13 (.accept _ 3 1 true (.inr ⟨rfl, rfl⟩) (by decide))
  refine ⟨s14, r14, ⟨3, [0, 1], by decide, ⟨by decide, rfl⟩, fun a h => ?_⟩,
    ⟨2, [1, 2], by decide, ⟨by decide, rfl⟩, fun a h => ?_⟩⟩
  · rcases mem_pair h with rfl | rfl
    · exact .inl (.inr ⟨rfl, rfl, rfl⟩)
    · exact .inr ⟨rfl, rfl, rfl⟩
  · rcases mem_pair h with rfl | rfl
    · exact .inl (.inl (.inl (.inr ⟨rfl, rfl, rfl⟩)))
    · exact .inl (.inl (.inr ⟨rfl, rfl, rfl⟩))

end Paxos
