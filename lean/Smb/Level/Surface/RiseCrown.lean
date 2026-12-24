import Smb.Level.Surface.RiseHead

/-! # On his way up near the floor: his head, from `$B15A` to `$DCF6`. With `crown` over him only the ceiling's `$9F` = 1 can happen, and the map stays. Checks. -/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- `flying`, and the map where his feet and sides are. -/
def headW : Follow := { held := flying.held ++ restRows, loose := flying.loose }
def calledOk (k : Fin 6) : Bool := late.tripOk headHs (some (0xDC64, [{ extEntry 0xDC64 0xF5 with cells := sorted (headC k ++ retC) }])) none headW (cuts2 (A := late) [])
  [{ extEntry 0xB15A 0xF7 with cells := sorted (headC k) }] []
def headJs : List (Station late) := [(.opt, ceilingJ, headW)]
def headOk (k : Fin 6) : Bool := late.tripOk headHs (some (0xDCF6, [{ extEntry 0xDCF6 0xF5 with cells := sorted throughC }])) none headW (cuts2 headJs)
  [{ extEntry 0xDC64 0xF5 with cells := sorted (headC k ++ retC) }] []
theorem called_ok : ∀ k, calledOk k = true := by native_decide
theorem head_ok : ∀ k, headOk k = true := by native_decide

end Smb.Level.Surface.Falling
