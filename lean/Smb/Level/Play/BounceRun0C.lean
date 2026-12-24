import Smb.Level.Play.BounceRun
import Smb.Level.Play.StandCuts

/-! # The check of `BlockObjectsCore` in `passing`: slot 0, with 38 to 52 runs left (see `BounceRun`) -/
namespace Smb.Level.Play.Bounce
open Smb.Level.Play.Idle

theorem runs0C : passing.runOk sizeHints 0 (casesOf 0 (some_ 38 15)) = true := by native_decide

end Smb.Level.Play.Bounce
