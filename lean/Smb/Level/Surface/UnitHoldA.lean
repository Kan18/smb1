import Smb.Level.Surface.UnitHoldKit

/-! # Short of the pole the collision does not take hold (see `UnitHoldKit`): pixel 2672 to 2815 -/
namespace Smb.Level.Surface.Steer

theorem restA : restOk 0x0A 0x70 0x90 = true := by native_decide

end Smb.Level.Surface.Steer
