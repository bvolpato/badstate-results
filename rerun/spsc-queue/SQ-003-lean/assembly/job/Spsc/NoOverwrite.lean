import Spsc.Spec
namespace Spsc

theorem noOverwrite (safe : IndexesAreSafe) (apart : SlotsDoNotCollide) : NoOverwrite := by
  intro N s pos reach wrote i low high
  have h := safe N s pos reach
  have := h.2.2.2.2.2 wrote
  exact apart N i s.tail high (by omega)

end Spsc
