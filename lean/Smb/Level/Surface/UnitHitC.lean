import Smb.Level.Surface.UnitHitCases

/-! # The table of his collision by the pole, big and crouching (see `UnitHitCases`) -/
namespace Smb.Level.Surface.Steer
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem hit_tableC : late.casesOk hitR 0xB15A 0xB15D 0xF7 hitRanges (hitCases (0, 4)) = true := by native_decide

end Smb.Level.Surface.Steer
