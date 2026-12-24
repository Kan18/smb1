import Smb.Level.Surface.UnitHitCases

/-! # The table of his collision by the pole, small (see `UnitHitCases`) -/
namespace Smb.Level.Surface.Steer
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem hit_tableA : late.casesOk hitR 0xB15A 0xB15D 0xF7 hitRanges (hitCases (1, 0)) = true := by native_decide

end Smb.Level.Surface.Steer
