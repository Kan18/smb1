import Smb.Level.Surface.HitPower

/-! # The movement of a power-up (`$BC85` to `$BCD8`) -/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def upto (a n : Nat) : VS := .set ((List.range n).map fun i => (a + i).toUInt8)
def movesOk (pc e : UInt16) (v : VS) : Bool := late.familiesOk (turnR [5]) (.set [5]) pc e 0xF7
  (famOf (his ++ (turnStack ++ sixKept)) [tailCase (missTail 5) (power ++ [(0x23, v)]) [power]])
/-- It still comes out of its block: to `$BCD2`, where its state, a count, is looked at. -/
theorem power_grows : movesOk 0xBC85 0xBCD2 (upto 1 127) = true := by native_decide
/-- It moves. -/
theorem power_moves : movesOk 0xBC85 0xBCD8 (upto 128 128) = true := by native_decide
/-- Below 6 its turn is over, else it is drawn. -/
theorem power_low : late.tripOk (turnR [5]) (some (0xAF08, sixEnds)) none sixAll [] [powerBox 0xBCD2 (power ++ [(0x23, upto 0 6)])] [] = true := by native_decide
theorem power_high : [upto 6 122, upto 128 128].all (movesOk 0xBCD2 0xBCD8) = true := by native_decide

end Smb.Level.Surface.Hits
