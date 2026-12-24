import Smb.Level.Play.Checks

/-!
# Mario's size and the player's number, in normal control

No frame of `Area.Checks` follows `$753` and `$754`. Here the frame of small Mario in normal control (`hOpen`, `tOpen`) has both cells held as well.
`SizeWalk*` and `SizeNear*` are the checks for the two areas of the surface.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

/-- The mode, with his size and the player's number. -/
def sizeHolds (m : Follow) : Follow := { m with held := 0x753 :: 0x754 :: m.held }
def sizeRuns {A : Area} (js : List (Station A)) : List (Station A) := js.map fun j => (j.1, j.2.1, sizeHolds j.2.2)
def sizeCells : List UInt16 := 0x753 :: 0x754 :: allCells

/-- `openAlts`, with the pipe among the cases in which `$756` is still 0. -/
def smallAlts : List Cells := [[(0x756, .set [0])], [(0x0E, .set [6, 9, 0xB])]]
def sizeHints : String := tailHints ++ "
track e
"

section
variable {A : Area} {s0 top : Nat} (k : A.Kit s0 top) (h : A.loadKeeps (0x753 :: 0x754 :: loadAll) = true)
def Area.Kit.sizeLoad : Joint A := loadJointIn A k.lim k.need k.fits k.loads (0x753 :: 0x754 :: loadAll) h
def Area.Kit.sizeHead : List (Station A) := sizeRuns (k.runs k.incJ k.moveJ [0x756])
def Area.Kit.sizeTail : List (Station A) := sizeRuns
  [(.opt, hitJoint A k.lim [9, 0xB] k.hitO, struckMode), (.opt, hitJoint A k.lim [0xB] k.hitB, struckMode),
    (.must, factJoint A k.lim 0xAF6D smallAlts, foes [0x70B, 0x756] []), (.must, k.sizeLoad h, foes [0x70B, 0x756] [])]
end

/-- What is run for an area. -/
structure Area.SizeChecks {A : Area} {s0 top : Nat} (k : A.Kit s0 top) : Prop where
  start : A.startOk sizeCells = true
  gate : ∃ h, A.gateOk h sizeCells = true
  keeps : A.loadKeeps (0x753 :: 0x754 :: loadAll) = true
  head : ∃ h, A.tripOk h (some (0xAEF6, lastOpen k.downs)) none (sizeHolds waiting) (cuts2 k.sizeHead) [gateBox stOpen] [] = true
  tail : ∃ h, A.tripOk h none none (sizeHolds openMode) (cuts2 (k.sizeTail keeps)) (lastOpen k.downs) [] = true

end Smb.Level.Play
