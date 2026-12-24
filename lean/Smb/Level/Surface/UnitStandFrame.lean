import Smb.Level.Surface.UnitSlide

/-! # The check of the frames `standJoints` (see `UnitSlide`) -/
namespace Smb.Level.Surface.Unit
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem stand_frame : passing.frameOk endHints standSt standWatch (cutsOf standJoints) = true := by native_decide

end Smb.Level.Surface.Unit
