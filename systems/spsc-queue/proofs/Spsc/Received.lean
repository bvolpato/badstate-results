import Spsc.Spec
namespace Spsc

theorem received (safe : IndexesAreSafe) (holds : SlotsHoldItems) : Received := by
  intro N s pos reach
  induction reach with
  | start => simp [start]
  | step s t before move ih =>
    have facts := safe N s pos before
    cases move with
    | loadHead h low high => exact ih
    | write idle room => exact ih
    | storeTail w => exact ih
    | loadTail t low high => exact ih
    | read idle some =>
      have item := holds N s pos before s.head (Nat.le_refl _) (by omega)
      simp only [idle, Bool.toNat_false, Nat.add_zero] at ih
      simp [item, ih, List.range_succ]
    | storeHead w =>
      simp only [w, Bool.toNat_true] at ih
      simp [ih]

end Spsc
