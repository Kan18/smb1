import Smb.Level.Play.BounceLoad
import Smb.Level.Play.EndingLoader

/-! # The check of the level loader's task 0 in `passing` (see `BounceLoad`): it may start a new pair of columns -/
namespace Smb.Level.Play.Bounce

theorem load0_ok : passing.loadOk loaderHints [taskCase 0] = true := by native_decide

end Smb.Level.Play.Bounce
