import Smb.Level.Surface.ScoreHints

/-! # `ScoreKit`: slot 1's own turn beside a live goomba -/
namespace Smb.Level.Surface.Score
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem own1_walk : ownOk (ownR1 .walk) 1 .walk Goon.all = true := by native_decide
end Smb.Level.Surface.Score
