import Smb.Level.Surface.ScoreHints

/-! # `ScoreKit`: slot 0's own turn -/
namespace Smb.Level.Surface.Score
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem own0 : ownOk ownR0 0 .off Goon.all = true := by native_decide
end Smb.Level.Surface.Score
