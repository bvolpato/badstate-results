import Spsc.Spec
namespace Spsc

theorem fifo (all : Received) : Fifo := by
  intro N s pos reach
  rw [all N s pos reach, List.length_range]

end Spsc
