import Smb.Sim.Flag.GfxTable

/-! The `FPGfx` table check (`native_decide`). -/
namespace Smb.Sim.Flag

theorem checkF_ok : checkF = true := by native_decide
theorem checkF1_ok : checkF1 = true := by native_decide


end Smb.Sim.Flag
