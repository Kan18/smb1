import Smb.Level.Surface.UnitShortKit

/-! # Short of the pole the collision does not take hold, pixel 2928 to 3039 (see `UnitShortKit`) -/
namespace Smb.Level.Surface.Steer
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem shortE : late.familiesOk shortR .top 0xB15A 0xB15D 0xF7 (shortFam 0x0B (spanX 0x70 0x70)) = true := by native_decide

end Smb.Level.Surface.Steer
