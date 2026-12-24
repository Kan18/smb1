import Smb.Level.Surface.ScoreKit

/-! # `ScoreKit`: the end of the frame -/
namespace Smb.Level.Surface.Score
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem tails : ([.walk, .flat, .dead, .off] : List Goon).all tailOk = true := by native_decide
end Smb.Level.Surface.Score
