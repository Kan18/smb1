import Smb.Sim.Bgc.Tables

/-! The two table checks of `PlayerBGCollision` (`native_decide`; several minutes for T1). -/
namespace Smb.Sim.Bgc

theorem checkT1_ok : checkT1 = true := by native_decide
theorem checkT2_ok : checkT2 = true := by native_decide

end Smb.Sim.Bgc
