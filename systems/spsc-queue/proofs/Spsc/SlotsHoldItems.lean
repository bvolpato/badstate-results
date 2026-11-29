import Spsc.Spec
namespace Spsc

/-- The invariant also needs the slot that is written and not published yet. -/
theorem held (safe : IndexesAreSafe) (apart : SlotsDoNotCollide) (N : Nat) (s : State)
    (pos : 0 < N) (reach : Reach hasRoom N s) :
    (∀ i, s.head ≤ i → i < s.tail → s.slots (i % N) = i) ∧
    (s.wrote = true → s.slots (s.tail % N) = s.tail) := by
  induction reach with
  | start => simp [start]
  | step s t before move ih =>
    have facts := safe N s pos before
    cases move with
    | loadHead h low high => exact ih
    | write idle room =>
      refine ⟨fun i low high => ?_, fun _ => by simp [put]⟩
      -- The new item goes to another slot than each item in the queue.
      simp only [hasRoom] at room
      have : i % N ≠ s.tail % N := apart N i s.tail high (by simp only at low; omega)
      simp only [put, this, ite_false]
      exact ih.1 i low high
    | storeTail w =>
      refine ⟨fun i low high => ?_, by simp⟩
      by_cases last : i = s.tail
      · subst last
        exact ih.2 w
      · exact ih.1 i low (by simp only at high; omega)
    | loadTail t low high => exact ih
    | read idle some => exact ih
    | storeHead w => exact ⟨fun i low high => ih.1 i (by simp only at low; omega) high, ih.2⟩

theorem slotsHoldItems (safe : IndexesAreSafe) (apart : SlotsDoNotCollide) : SlotsHoldItems :=
  fun N s pos reach => (held safe apart N s pos reach).1

end Spsc
