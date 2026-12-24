import Smb.Level.Surface.UnitHoldKit

/-! # Short of the pole the collision does not take hold (see `UnitHoldKit`): pixel 2816 to 2927 -/
namespace Smb.Level.Surface.Steer

theorem restB : restOk 0x0B 0 0x70 = true := by native_decide

end Smb.Level.Surface.Steer
