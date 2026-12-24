import Smb.Level.Surface.NapKit

/-! # `NapKit`: the other slots, and the numbers -/
namespace Smb.Level.Surface.Naps
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem stills : ([2, 3, 4] : List Foe).all stillOk = true := by native_decide
theorem sixes : sixOk = true := by native_decide
theorem passes : ([0, 1, 2, 3, 4] : List Foe).all passOk = true := by native_decide
end Smb.Level.Surface.Naps
