import Smb.Level.Surface.HurtClear

/-!
# Who can hurt him, by the frame's parity: the boxes

Goombas touch him in even frames only, hammers in odd ones. All checks go from the enemies (`$AEF6`) to the end of the frame, in `last`. They are read in `PurseTurn`.
-/
namespace Smb.Level.Surface.Purse
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface Smb.Level.Surface.Hurts

/-- `$0E` is not 9 to `$C`. -/
def awayM : Follow := { held := [], loose := [(0x0E, .set [3, 4, 5, 6])] }
def awayJs : List (Station last) := [(.must, lastHurts.loadJ, awayM)]
def awayBox (l : Cells) (e : UInt8) : Box := { extEntry 0xAEF6 0xF9 with cells := sorted (((0x0E, .set [e]) :: l) ++ bodyC) }
/-- In a pipe, on the pole or in a hole, with `l` known: nothing hurts him. -/
def awayOk (l : Cells) (e : UInt8) : Bool := last.tripOk (tailH ++ slide ++ "track 30 32\n") none none awayM (cuts2 awayJs) [awayBox l e] []
def evenC : Cells := [(9, evens)]
def oddC : Cells := (9, odds) :: lowC

/-- In normal control in an odd frame with no hammer about: only the end of the time. -/
def oddJs : List (Station last) := [(.opt, lastHurts.forceJ, killM), (.must, lastHurts.loadJ, powerM)]
def oddOk : Bool := last.tripOk (tailH ++ "track 30 32\n") none none powerM (cuts2 oddJs) [{ extEntry 0xAEF6 0xF9 with cells := sorted (((0x0E, .set [8]) :: (0x747, .set [0]) :: oddC) ++ bodyC) }] []

/-- The frame counter. -/
def nineM : Follow := { held := [9] }
def nineOk : Bool := last.tripOk (tailHints ++ slide) none none nineM (cuts2 ([(.must, lastHurts.loadJ, nineM)] : List (Station last))) [{ extEntry 0xAEF6 0xF9 with cells := bodyC }] []

/-! ## A power-up that has just come out of its block

It grows, and touches nobody. Its state `$23` tells at the end of the frame: 1 or 2. -/

def freshC : Cells := [(0x14, .set [1]), (0x1B, .set [0x2E]), (0x23, .set [1])]
/-- The loader. -/
def loadS : Joint last := loadJointIn last last_limits (fun _ => True) Halt.lastKit.fits (Area.loads last_loader) [0x0E, 0x23] (by native_decide)
def growM : Follow := { held := [], loose := [(0x23, .set [1, 2])] }
def freshR : String := tailH ++ "track 30 32\ntrack 14\ntrack 1b\ntrack 23\n"
/-- From the enemies on: it grows. -/
def growOk : Bool := last.tripOk freshR none none growM (cuts2 ([(.must, loadS, growM)] : List (Station last))) [{ extEntry 0xAEF6 0xF9 with cells := sorted ((0x0E, .set [8]) :: freshC ++ bodyC) }] []

end Smb.Level.Surface.Purse
