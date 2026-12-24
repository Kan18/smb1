import Smb.Level.Surface.ScoreKit

/-! # `ScoreKit`: the other slots, and the numbers -/
namespace Smb.Level.Surface.Score
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem stills : ([2, 3, 4] : List Foe).all stillOk = true := by native_decide
theorem sixes : sixOk = true := by native_decide
theorem nums : ([0, 1] : List Foe).all numOk = true := by native_decide
theorem passes : ([2, 3, 4] : List Foe).all passOk = true := by native_decide
end Smb.Level.Surface.Score
