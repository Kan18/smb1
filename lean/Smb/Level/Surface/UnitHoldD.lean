import Smb.Level.Surface.UnitHoldKit

/-! # Short of the pole the collision does not take hold (see `UnitHoldKit`): pixel 3040 to 3071 -/
namespace Smb.Level.Surface.Steer

theorem restD : restOk 0x0B 0xE0 0x20 = true := by native_decide

end Smb.Level.Surface.Steer
