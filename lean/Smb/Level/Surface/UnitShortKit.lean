import Smb.Level.Surface.LateNear
import Smb.Level.Surface.UnitSteerChecks

/-!
# Short of the pole the collision does not take hold: the cases of the check

From `$B15A` to `$B15D`, at pixel 2672 to 3135 (`$6D` = `$0A` with `$86` from `$70` on, `$6D` = `$0B`, or `$6D` = `$0C` with `$86` below `$40`), with nothing known of the blocks but what the area
says: the pole's tiles are in column 6 of the first buffer page only, and his probes read the columns 7 to 31 and 0 to 4.
-/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def spanX (a n : Nat) : VS := .set ((List.range n).map fun i => (a + i).toUInt8)
/-- The cells of the probes are kept apart, so that the column is known where the tile is read. -/
def shortR : String := lastHints ++ pole ++ slide ++ "\ntrack 9f\nsplitcb 1d dc64 dc86 1 2 3\nsplitcb 9f dccb dcf5 1 80\nreads dee8 0-1 b e 86 6d6 757 75d 340\n" ++
  String.join (["2", "4", "5", "6", "7", "eb", "86", "6d", "ce", "0", "1", "e"].map fun s => "track " ++ s ++ "\n") ++
  String.join (["e3e9", "e3e8", "e3ec", "e3f0"].map fun f => "reads " ++ f ++ " 0-7ff\npsplita " ++ f ++ "\n")

/-- What the collision leaves alone: the stack above its own calls, and the timers `$747`, `$70B`. -/
def shortW : List (UInt16 × UInt16) := allBut [0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC, 0x1FD, 0x1FE, 0x1FF, 0xB5, 0x747, 0x70B]
def shortPre (pg : UInt8) (x : VS) : Cells := sorted ([(0x0E, .set [8]), (0x747, .set [0]), (0x70B, .set [0]), (0x1D, .set [0, 1, 2]), (0x1F8, .set [0xF5]), (0x1F9, .set [0xAE])] ++
  bodyC ++ [(0x6D, .set [pg]), (0x86, x)])
/-- He is in control as before, or goes into a pipe. -/
def shortFam (pg : UInt8) (x : VS) : List Family := [⟨shortW, [⟨shortPre pg x, [[(0x0E, .set [3, 8])]]⟩]⟩]

end Smb.Level.Surface.Steer
