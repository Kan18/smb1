import Smb.Level.Surface.UnitShortKit

/-! # Short of the pole the collision does not take hold, page `0x0C` (see `UnitShortKit`) -/
namespace Smb.Level.Surface.Steer
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem shortB : late.familiesOk shortR .top 0xB15A 0xB15D 0xF7 (shortFam 0x0C (spanX 0 0x40)) = true := by native_decide

end Smb.Level.Surface.Steer
