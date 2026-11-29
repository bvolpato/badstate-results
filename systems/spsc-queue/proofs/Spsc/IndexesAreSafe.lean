import Spsc.Spec
namespace Spsc

theorem indexesAreSafe : IndexesAreSafe := by
  intro N s pos reach
  induction reach with
  | start => simp [start]
  | step s t _ move ih =>
    obtain ⟨a, b, c, d, e, f⟩ := ih
    cases move with
    | loadHead h low high => exact ⟨high, b, c, d, e, f⟩
    | write idle room =>
      refine ⟨a, b, c, d, e, fun _ => ?_⟩
      simp only [hasRoom] at room
      -- What the producer knows is old, so there is at least as much room as it sees.
      show s.tail - s.head < N
      omega
    | storeTail w =>
      have := f w
      exact ⟨a, by simp only; omega, by simp only; omega, by simp only; omega,
        fun h => by have := e h; simp only; omega, by simp⟩
    | loadTail t low high => exact ⟨a, high, c, d, e, f⟩
    | read idle some => exact ⟨a, b, c, d, fun _ => by simp only; omega, f⟩
    | storeHead w =>
      have := e w
      exact ⟨by simp only; omega, b, by simp only; omega, by simp only; omega, by simp,
        fun h => by have := f h; simp only; omega⟩

end Spsc
