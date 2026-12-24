import Smb.Level.Surface.ScoreKit

/-! # `ScoreKit`: the fireballs, slot 0 without a live goomba -/
namespace Smb.Level.Surface.Score
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem fire_none : fireOk fireHints [.dead, .off, .flag] = true := by native_decide
end Smb.Level.Surface.Score
