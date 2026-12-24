import Smb.Level.Play.BounceRun
import Smb.Level.Play.StandCuts

/-! # The check of `BlockObjectsCore` in `passing`: slot 1, with 38 to 52 runs left (see `BounceRun`) -/
namespace Smb.Level.Play.Bounce
open Smb.Level.Play.Idle

theorem runs1C : passing.runOk sizeHints 1 (casesOf 1 (some_ 38 15)) = true := by native_decide

end Smb.Level.Play.Bounce
