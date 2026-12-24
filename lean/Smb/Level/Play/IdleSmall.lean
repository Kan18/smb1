import Smb.Level.Play.IdleSmallCuts
import Smb.Level.Play.IdleHints

/-! # The check of a frame in which small Mario is in normal control (see `IdleSmallCuts`) -/
namespace Smb.Level.Play.Idle
open Smb.Sum

set_option maxRecDepth 100000 in
theorem small_frame : passing.frameOk movedHints smallSt restS (cutsOf smallJs) = true := by native_decide

end Smb.Level.Play.Idle
