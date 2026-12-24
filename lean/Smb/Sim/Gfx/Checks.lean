import Smb.Sim.Gfx.Tables

/-! The four table checks of `PlayerGfxHandler` (`native_decide`). -/
namespace Smb.Sim.Gfx

theorem checkB_ok : checkB = true := by native_decide
theorem checkP1a_ok : checkP1a = true := by native_decide
theorem checkP1b_ok : checkP1b = true := by native_decide
theorem checkN_ok : checkN = true := by native_decide
theorem checkS_ok : checkS = true := by native_decide

end Smb.Sim.Gfx
