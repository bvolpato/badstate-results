import Spsc.Spec
namespace Spsc

theorem offByOneIsCaught : OffByOneIsCaught := by
  -- One slot. The producer writes item 0, then item 1 over it. The consumer reads item 1 first.
  have s1 := Reach.step (room := tooMuchRoom) (N := 1) _ _ .start
    (.write start rfl (by simp [tooMuchRoom, start]))
  have s2 := Reach.step _ _ s1 (.storeTail _ rfl)
  have s3 := Reach.step _ _ s2 (.write _ rfl (by simp [tooMuchRoom, start]))
  have s4 := Reach.step _ _ s3 (.loadTail _ 1 (by simp [start]) (by simp [start]))
  have s5 := Reach.step _ _ s4 (.read _ rfl (by simp [start]))
  refine ⟨_, s5, ?_⟩
  simp [start, put]

end Spsc
