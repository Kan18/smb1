import Smb.Level.Play.SeeCuts

/-!
# `$755` in a frame of small Mario

The frame of `LockKit`, for a small Mario whom no injury makes blink (`$756` = `$79E` = 0), with `$755` held up to his routine and drawn anew behind the enemies. So the scroll handler finds
the `$755` of the frame before, and behind the frame it is his place on the screen. Here are the modes and the first half; the second half and `Area.SeeChecks` are in `SeeEnd`.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

/-- Up to his routine. -/
def seeWait : Follow := { lockHolds waiting with held := 0x755 :: 0x79E :: (lockHolds waiting).held }
/-- Behind it: `ex` are the cells of the draw. -/
def seeEnds (ex : List UInt16) (m : Follow) : Follow := { m with held := ex ++ 0x79E :: (lockEnds m).held }
def seeWatch : List UInt16 := 0x755 :: 0x79E :: lockCells
def seeAll : List UInt16 := 0x755 :: 0x79E :: 0x723 :: 0x785 :: 0xB5 :: loadAll

def lastSee (ds : List UInt8) : List Box := (lastOpen ds).map fun b => { b with cells := b.cells ++ [(0x79E, .set [0])] }

section
variable {A : Area} {s0 top : Nat} (k : A.Kit s0 top) (hc : A.casesOk stillHints 0x8100 0x8119 0xFC clockRanges stillCases = true) (hh : A.puts holeCells = true)
def Area.Kit.seeRest : List (Station A) :=
  [(.opt, k.aim, lockHolds (moving [])), (.opt, k.sink, lockHolds (moving [])), (.opt, shoveJoint A k.lim k.push, lockHolds (pushed [])), (.opt, holeJoint A k.lim hh, lockEnds (pushed []))]
def Area.Kit.seeHead : List (Station A) :=
  (.must, pauseJoint A k.lim, seeWait) :: (.gate, stillJoint A hc, seeWait) :: (.must, k.incJ, seeWait) :: (.each, k.moveJ, lockHolds (moving [])) :: k.seeRest hh
end

end Smb.Level.Play
