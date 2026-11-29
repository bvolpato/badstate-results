import Spsc.Spec
namespace Spsc

theorem slotsDoNotCollide : SlotsDoNotCollide := by
  intro N i j less near same
  -- If both remainders are equal, N divides the distance. A distance below N must then be 0.
  have divides := Nat.sub_mod_eq_zero_of_mod_eq same.symm
  rw [Nat.mod_eq_of_lt near] at divides
  omega

end Spsc
