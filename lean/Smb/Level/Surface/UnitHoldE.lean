import Smb.Level.Surface.UnitHoldKit

/-! # Short of the pole the collision does not take hold (see `UnitHoldKit`): pixel 3072 to 3135 -/
namespace Smb.Level.Surface.Steer

theorem restE : restOk 0x0C 0 0x40 = true := by native_decide

end Smb.Level.Surface.Steer
