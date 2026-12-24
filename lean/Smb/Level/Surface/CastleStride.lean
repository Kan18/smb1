import Smb.Level.Surface.CastlePace
import Smb.Level.Surface.CastleWayFrame

/-!
# A frame of the walk behind the pole: cut and boxes

As `CastleWay`, with the walk (`strideCut`, `$B0E9` to `$B15D` at S = `$F5`) in the place of the pole's routine. His height, `$9F`, `$433` and `$70A` are kept from
frame to frame besides, for the fall behind the block, and `$77F`, so that a frame that moves him is one that counts. Nothing is said of `$723`: `PlayerEndLevel` takes the lock off behind the cut.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def airCells : List UInt16 := [0x9F, 0x433, 0x70A]
def strideHead : Follow := { held := 0x77F :: gripCellsAt.filter (· != 0x723) ++ airCells ++ [0x26, 0x27] ++ wayHeld }
def strideTail : Follow := { held := 0x77F :: gripCellsAt ++ airCells ++ wayHeld, loose := [(0x26, .set [0]), (0x27, .set [0])] }

/-- On the pole, with `$77F` followed too; the second half is that of the walk. -/
def poleHead : Follow := { held := 0x77F :: wayHead.held }
def headCutsP : List (Play.Kind × Cut × Follow) := [(.must, pauseCut last.G, poleHead), (.gate, timersCut, poleHead), (.must, holdCut, poleHead)]
def poleWatch : List UInt16 := poleHead.held ++ slots
theorem pole_within : ((poleHead.cells ++ stWay.map (·.1)).all poleWatch.contains) = true := by native_decide

/-- What his routine may write on the walk. -/
def strideRanges : List (UInt16 × UInt16) := walkRanges ++ shiftRanges ++ footRanges
def strideNew : Cells :=
  [(0x0E, .set [5]), (0x1D, .set [0, 2]), (0x6D, .set [0x0C]), (0xB5, .set [1]), (0xCE, .set (ups 0xA0 0xB0)), (0x490, .set [0xFF])]
def strideCut : Cut where
  pc := 0xB0E9
  pre b := b.s == 0xF5 && b.p.sub (.set flags) && low b && (autoCells 5 1).all fun d => (known last.G b d.1).sub d.2
  after b := [pastBox b 0xB15D strideRanges strideNew]

def headCutsS : List (Play.Kind × Cut × Follow) := [(.must, pauseCut last.G, strideHead), (.gate, timersCut, strideHead), (.must, strideCut, strideHead)]
def tailCutsS : List (Play.Kind × Cut × Follow) := [(.must, loadCutM, strideTail)]
def strideWatch : List UInt16 := strideHead.held ++ slots
theorem stride_within : ((strideHead.cells ++ stWay.map (·.1)).all strideWatch.contains) = true := by native_decide
/-- The walk leaves the map, the loader's own cells and the blocks alone. -/
def strideSpare : List UInt16 := (idle ++ way).map (fun d => d.1) ++ loaderCells ++ [0x70B, 0x74E, 0x746, 0x747, 0x723, 0x759]
theorem stride_spare : (strideSpare.all fun a => decide (a < 0x800) && !inRanges strideRanges a) = true := by native_decide

/-- With the lock on, whatever it is, the screen stands. -/
def lockedCells : List Cells := ([0, 1, 2] : List UInt8).map fun d => [(0x6FF, VS.set [d]), (0x723, .set (ups 1 0xFF))]
theorem locked_table : last.casesOk footHints 0xB14C 0xB15A 0xF5 edgeRanges (blocks.flatMap fun b => lockedCells.map (restCase b)) = true := by native_decide

/-- The pull stays. -/
def pullRanges : List (UInt16 × UInt16) := walkRanges.filter (fun r => r.1 != 0x6FF) ++ [(0x6FF, 0x709)]
def pullCase : Cells × Cells := (setAll (anywhere ++ [(0x1D, .set [0, 2]), (0xCE, .set (ups 0xA0 0xB0)), (0x9F, .set (ups 0 5))] ++ autoCells 5 1), [])
theorem pull_table : last.casesOk fallHints 0xB0E9 0xB14C 0xF5 pullRanges [pullCase] = true := by native_decide

end Smb.Level.Surface.Home
