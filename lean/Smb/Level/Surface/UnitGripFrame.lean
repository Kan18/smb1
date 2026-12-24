import Smb.Level.Surface.UnitGrip

/-! # The check of the frames `running` with `$0E` followed behind `RunGameTimer` (see `UnitGrip`) -/
namespace Smb.Level.Surface.Unit
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem grip_frame : passing.frameOk gripHints runStart running (cutsOf gripJoints) = true := by native_decide

end Smb.Level.Surface.Unit
