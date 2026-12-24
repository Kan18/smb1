import Smb.Level.Surface.LanePass
import Smb.Level.Surface.LaneArea

/-!
# His speed, his height and his box from one frame to the next: the classes, and his routine

A goomba is stomped if the bottom of his box, `$CE` + `$20` at every size, is at its top (`$C6`) or below it. Two things have to be known besides `Rowed`:

* `spots`: his box, which in some frames is the one of the frame before: it is above a goomba's box (`farC`), or he is off the screen up or down, or `$CE` is at `$A6` or lower down, or he has just
  landed (`$A0` or lower down, and does not fall);
* `gaits`: the speed `$9F` = `$FC` is that of a stomp for up to 7 frames (the gravity is `$28`), while he climbs 4 pixels a frame at most: `climbC i` is `i` frames behind it, with `$CE` at `$A0` - 4 `i` or lower
  down. This is for who has not jumped since the exit pipe, `$70A` = `$28`; a jump sets one of `leapV`. `newC`: he has not even fallen yet, `$709` is 0 and he is above the goombas.

`gaitsOk` and `spotsOk`: what his routine does to them, `$B0E9` to `$B14F` and `$B14F` to `$B15A`.
-/
namespace Smb.Level.Surface.Lanes
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- `$70A` behind a jump. -/
def leapV : VS := .set [0x70, 0x60, 0x90]
def freshC : Cells := [(0x709, .set [0x28]), (0x70A, .set [0x28])]
def leptC : Cells := [(0x70A, leapV)]
def onC (lo hi : Nat) : Cells := [(0xB5, .set [1]), (0xCE, bytes fun u => decide (lo ≤ u.toNat ∧ u.toNat < hi))]
/-- At most `$90`, the pipe's top, and what the collision makes of a height below `$A0`. -/
def lowNew : Cells := onC 0 0xA0 ++ [(0x9F, .set [0, 1])]
def newC : Cells := [(0x70A, .set [0x28]), (0x709, .set [0])] ++ lowNew
def fallC : Cells := freshC ++ [(0x9F, .set [0, 1, 2, 3, 4])]
/-- The greatest speed is 4, and it is 5 for as long as `$433` is below `$80`. -/
def fastC : Cells := freshC ++ [(0x9F, .set [4, 5]), (0x433, bytes (· < 0x80))]
def slowC : Cells := freshC ++ [(0x9F, .set [0xFD, 0xFE, 0xFF])]
def frac (i : Nat) : VS := bytes fun u => decide (40 * i ≤ u.toNat ∧ u.toNat < 40 * i + 40)
/-- `i` frames behind a stomp. -/
def climbC (i : Nat) : Cells := freshC ++ [(0x9F, fcC.head!.2), (0x433, frac i), (0xCE, bytes fun u => decide (160 - 4 * i ≤ u.toNat)), (0xB5, .set [1])]
def gaits : List Cells := [leptC, newC, fallC, fastC, slowC] ++ (List.range 7).map climbC

/-- On a goomba's height. -/
def nearC : Cells := [(0xB5, .set [1]), (0xCE, bytes (0xA6 ≤ ·))]
def landC : Cells := [(0xB5, .set [1]), (0xCE, bytes (0xA0 ≤ ·)), (0x9F, bytes fun u => u = 0 || 0x80 ≤ u)]
/-- Above the screen, and the bits in `$3D0` say so. -/
def upC : List Cells := [[(0xB5, .set [0]), (0xCE, .set [0])], [(0xB5, .set [0]), (0xCE, bytes fun u => 1 ≤ u && u < 0xE0)], [(0xB5, .set [0xFF])]].map (· ++ unseenV)
def spots : List Cells := farC ++ (nearC :: landC :: upC)

/-! ## His routine -/

def readR : String := String.join (["8e04", "b0e6", "b1dd", "b200", "b213", "b21f", "b273", "b329", "b450", "b58f", "b5cc", "bf09"].map fun f => s!"reads {f} 709-70a 9f 433 ce b5 1d\n")
def gaitR : String := frameHints ++ "\ntrack 709 70a\ntrack 9f\ntrack 433\ntrack ce\ntrack b5\ntrack 1d\nsplitcb 70a 8000 ffff 28 29\nsplitcb 433 8000 ffff 28 50 78 80 a0 c8 f0\nsplitcb 709 8000 ffff 1\n" ++ readR
def spotR : String := frameHints ++ "\ntrack ce\ntrack b5\ntrack 3d0\ntrack 4ac 4af\ntrack 3b8\ntrack 499\ntrack 2\n"
/-- In the air, and on the ground. -/
def states : List Cells := [[(0x1D, .set [1, 2])], [(0x1D, .set [0])]]
def modeAll : Cells := [(0x0E, .set [8, 0xA])]
/-- `slowC`, or `fallC`. -/
def slowly : Cells := freshC ++ [(0x9F, .set [0xFD, 0xFE, 0xFF, 0, 1, 2, 3, 4])]
/-- `climbC 5`, by whether `$433` runs over. -/
def five (f : UInt8 → Bool) : Cells := freshC ++ [(0x9F, fcC.head!.2), (0x433, bytes fun u => 200 ≤ u && u < 240 && f u), (0xCE, bytes fun u => decide (140 ≤ u.toNat)), (0xB5, .set [1])]
def climbLow : Cells := five (· < 216)
def climbHigh : Cells := five (216 ≤ ·)
/-- By whether `$433` runs over, or comes to `$80`. -/
def fourC (a b : Nat) : Cells := freshC ++ [(0x9F, .set [4]), (0x433, bytes fun u => decide (a ≤ u.toNat ∧ u.toNat < b))]
def fastBut (a b : Nat) : Cells := freshC ++ [(0x9F, .set [4, 5]), (0x433, bytes fun u => decide (a ≤ u.toNat ∧ u.toNat < b))]
def gaitSteps : List (Cells × List Cells) := [0x70, 0x60, 0x90].map (fun v => ([(0x70A, .set [v])], [leptC])) ++
  [(newC, [leptC, newC, fallC]), (freshC ++ [(0x9F, .set [0, 1, 2, 3])], [leptC, fallC]), (fourC 0 0x58, [leptC, fallC, fastC]), (fourC 0x58 0xD8, [leptC, fallC]), (fourC 0xD8 0x100, [leptC, fallC, fastC]),
   (fastBut 0 0x58, [leptC, fallC, fastC]), (fastBut 0x58 0x80, [leptC, fallC, fastC]), (slowC, [leptC, slowly])] ++
  ([0, 1, 2, 3, 4, 6].map fun i => (climbC i, [leptC, slowC, climbC i, climbC (i + 1)])) ++
  [(climbLow, [leptC, climbC 5, climbC 6]), (climbHigh, [leptC, climbC 5, slowC])]
def gaitCases : List Play.Case := gaitSteps.flatMap fun g => states.map fun s => ⟨sorted (modeAll ++ (s ++ g.1)), g.2⟩
def boxW : List (UInt16 × UInt16) := [(0, 7), (0x1E0, 0x1F7), (0x3AD, 0x3AD), (0x3B8, 0x3B8), (0x3D0, 0x3D0), (0x4AC, 0x4AF)]
def small (b : Bool) : Cells := [(0x499, .set (if b then [0] else [1, 2]))]
/-- Where he is behind his movement, and his box. `$B5` in 2 to `$FE` does not come up. -/
def spotCases : List Play.Case :=
  [⟨[(0xB5, .set [1]), (0xCE, bytes (· < 0xA6))], farC⟩, ⟨nearC, [nearC]⟩] ++ skies.map (fun u => ⟨u, [unseenV]⟩) ++
  [false, true].flatMap fun b => [(0xE0, 0xEB), (0xEC, 0xF7), (0xF8, 0xFF)].map fun v => ⟨sorted ([(0xB5, .set [0]), (0xCE, bytes fun u => v.1 ≤ u && u ≤ v.2)] ++ small b), farC⟩
def gaitsOk (A : Area) : Bool := A.passOk [0xB15A] gaitR 0xB0E9 0xB14F 0xF7 moveRanges gaitCases
def spotsOk (A : Area) : Bool := A.passOk [] spotR 0xB14F 0xB15A 0xF7 boxW spotCases

end Smb.Level.Surface.Lanes
