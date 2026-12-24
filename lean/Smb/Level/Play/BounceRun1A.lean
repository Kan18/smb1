import Smb.Level.Play.BounceRun
import Smb.Level.Play.StandCuts

/-! # The check of `BlockObjectsCore` in `passing`: slot 1, with 0 to 16 runs left (see `BounceRun`) -/
namespace Smb.Level.Play.Bounce
open Smb.Level.Play.Idle

theorem runs1A : passing.runOk sizeHints 1 (casesOf 1 (some_ 0 17)) = true := by native_decide

end Smb.Level.Play.Bounce
