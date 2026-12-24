import Smb.Level.Surface.ScoreKit

/-! # `ScoreKit`: the fireballs, slot 0 with a goomba on its feet and a new number -/
namespace Smb.Level.Surface.Score
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem fire_woke : fireOk fireHints [.woke] = true := by native_decide
end Smb.Level.Surface.Score
