import Smb.Level.Surface.ScoreHints

/-! # `ScoreKit`: slot 1's own turn beside an empty slot -/
namespace Smb.Level.Surface.Score
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem own1_off : ownOk (ownR1 .off) 1 .off Goon.all = true := by native_decide
end Smb.Level.Surface.Score
