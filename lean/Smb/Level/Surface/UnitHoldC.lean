import Smb.Level.Surface.UnitHoldKit

/-! # Short of the pole the collision does not take hold (see `UnitHoldKit`): pixel 2928 to 3039 -/
namespace Smb.Level.Surface.Steer

theorem restThird : restOk 0x0B 0x70 0x70 = true := by native_decide

end Smb.Level.Surface.Steer
