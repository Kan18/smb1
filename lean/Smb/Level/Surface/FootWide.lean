import Smb.Level.Surface.FootKeep

/-! # `Follows` for rows 9 to 11 in full: `low`, and the floor of columns 184 to 191 as well -/
namespace Smb.Level.Surface.Steer

def lows : List UInt16 := Falling.brows ++ Falling.soles
theorem lows_start : startL lows = true := by native_decide
theorem lows_gate : gateL lows = true := by native_decide
theorem lows_routine : routineL lows = true := by native_decide
theorem lows_out : outL lows = true := by native_decide
theorem lows_follows : Follows lows := ⟨lows_start, lows_gate, lows_routine, lows_out⟩

end Smb.Level.Surface.Steer
