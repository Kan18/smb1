import Smb.Level.Surface.UnitSlide

/-! # The check of the frames `slideJoints` (see `UnitSlide`) -/
namespace Smb.Level.Surface.Unit
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem slide_frame : passing.frameOk arrivedHints slideSt resting (cutsOf slideJoints) = true := by native_decide

end Smb.Level.Surface.Unit
