import Smb.Level.Surface.FootKeep
import Smb.Level.Surface.RiseHead

/-! # `Follows` for rows 8 to 11 in full and row 7 of the columns 190 to 198: what `Open` reads of the map -/
namespace Smb.Level.Surface.Steer
open Smb.Level.Surface.Falling (restRows)

def sevens : List UInt16 := [0x64E, 0x64F, 0x570, 0x571, 0x572, 0x573, 0x574, 0x575, 0x576]
def openRows : List UInt16 := sevens ++ restRows
theorem openRows_start : startL openRows = true := by native_decide
theorem openRows_gate : gateL openRows = true := by native_decide
theorem openRows_routine : routineL openRows = true := by native_decide
theorem openRows_out : outL openRows = true := by native_decide
theorem openRows_follows : Follows openRows := ⟨openRows_start, openRows_gate, openRows_routine, openRows_out⟩

end Smb.Level.Surface.Steer
