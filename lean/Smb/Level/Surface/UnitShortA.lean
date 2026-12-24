import Smb.Level.Surface.UnitShortKit

/-! # Short of the pole the collision does not take hold, page `0x0B` (see `UnitShortKit`) -/
namespace Smb.Level.Surface.Steer
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem shortA : late.familiesOk shortR .top 0xB15A 0xB15D 0xF7 (shortFam 0x0B (spanX 0xE0 0x20)) = true := by native_decide

end Smb.Level.Surface.Steer
