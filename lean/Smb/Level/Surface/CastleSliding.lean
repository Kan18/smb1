import Smb.Level.Surface.CastleDown
import Smb.Level.Surface.CastleStride

/-!
# A frame of the slide (`$0E = 4`): the pole as data, cuts and boxes

`Shaft` is what a level has to say of its flagpole: his page and pixel on it, the screens' edges that are allowed, and the tiles of the columns around it. The cases of
`CastleDown` are those of `surfaceShaft` (`shaft_slide`), and `Shaft.stepCase` says besides how far he goes in one frame, from each height.

The cuts of a frame: pause, timers, his routine (`slidCut`, `$B0E9` to `$B15D` at S = `$F7`), then behind the enemies `FlagpoleRoutine` (`flagCut`, `$AF32` to `$AF35`) and
the loader (`loadCutM`). `$D4`, `$1B` and `$14` of the sixth slot are followed: nothing else touches a flag there.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-! ## The pole as data -/

structure Shaft where
  page : UInt8
  /-- `$86` while he slides, facing right. -/
  pixel : UInt8
  /-- What `$71A` to `$71D` may be. -/
  screens : List Cells
  /-- The tiles the walk needs too, and all rows of the pole's columns. -/
  near : Cells
  all : Cells

namespace Shaft
/-- On the pole at one of the heights `ys`: `gripCells` for any pole. -/
def cells (P : Shaft) (sc : Cells) (z : UInt8 × UInt8) (ys : List UInt8) : Cells :=
  [(0x1D, .set [3]), (0x33, .set [1]), (0x57, .set [0]), (0x705, .set [0]), (0x6D, .set [P.page]), (0x86, .set [P.pixel]), (0xCE, .set ys), (0xB5, .set [1]),
    (0x490, .set [0xFD, 0xFF]), (0x70B, .set [0]), (0x723, .set locks), (0x74E, .set [1]), (0x754, .set [z.1]), (0x714, .set [z.2])] ++ sc ++ P.near
def post (P : Shaft) (z : UInt8 × UInt8) (ys : List UInt8) : Cells :=
  [(0x1D, .set [3]), (0x33, .set [1]), (0x57, .set [0]), (0x705, .set [0]), (0x6D, .set [P.page]), (0x86, .set [P.pixel]), (0xCE, .set ys), (0xB5, .set [1]),
    (0x490, .set [0xFF]), (0x754, .set [z.1]), (0x714, .set [z.2])]
def slideCase (P : Shaft) (g : UInt8 × List UInt8 × List UInt8) (sc : Cells) (z : UInt8 × UInt8) (v : UInt8) : Cells × Cells :=
  (setAll (P.cells sc z g.2.1 ++ autoCells 4 g.1 ++ P.all ++ [(0x723, .set [v])]),
    (0x0E, .set [4]) :: (0x723, .set [v + 1]) :: (0x789, .set [0]) :: P.post z g.2.2)
def slideCases (P : Shaft) (g : UInt8 × List UInt8 × List UInt8) (sc : Cells) : List (Cells × Cells) := sizes.flatMap fun z => counts.map (P.slideCase g sc z)
end Shaft

/-- The button `FlagpoleSlide` holds for him. -/
def button (y : UInt8) : UInt8 := if y < 0x9E then 4 else 0
/-- Where one frame takes him from `y`. -/
def downTo (y : UInt8) : List UInt8 := if y < 0x9E then [y + 1, y + 2] else if y < 0xA0 then [y] else [0xA0]
def heights : List UInt8 := spread 0x08 0xA2
def Shaft.stepCase (P : Shaft) (sc : Cells) (y : UInt8) : Cells × Cells :=
  (setAll ((P.cells sc (0, 0) [y]).filter (fun d => d.1 != 0x754 && d.1 != 0x714) ++ autoCells 4 (button y) ++ P.all ++
    [(0x723, .set counts), (0x754, .set [0, 1]), (0x714, .set [0, 4])]), [(0xCE, .set (downTo y))])
def Shaft.stepCases (P : Shaft) (sc : Cells) : List (Cells × Cells) := heights.map (P.stepCase sc)

/-- The pole of 1-1's surface: at pixel `$C59`, the screen from `$BD9` to `$C49`. -/
def surfaceShaft : Shaft := ⟨0x0C, 0x59, screens, poleMap, rowsFrom 0⟩
theorem shaft_slide (g : UInt8 × List UInt8 × List UInt8) (sc : Cells) : surfaceShaft.slideCases g sc = Home.slideCases g sc := rfl

/-! ## The cuts -/

def slidNew : Cells := [(0x0E, .set [4]), (0x1D, .set [3]), (0xB5, .set [1]), (0xCE, .set heights), (0x490, .set [0xFF])]
def slidCut (A : Area) (b : UInt8) : Cut where
  pc := 0xB0E9
  pre x := x.s == 0xF7 && x.p.sub (.set flags) && low x && (autoCells 4 b).all fun d => (known A.G x d.1).sub d.2
  after x := [pastBox x 0xB15D slideRanges slidNew]

def flagPre : Cells := [(0x0E, .set [4]), (0x1B, .set [0x30]), (0x1D, .set [3]), (0xCE, .set heights)]
def flagCut (A : Area) : Cut where
  pc := 0xAF32
  pre x := x.s == 0xF9 && x.p.sub (.set flags) && low x && flagPre.all fun d => (known A.G x d.1).sub d.2
  after x := [pastBox x 0xAF35 flagRanges [(0x0E, .set [4, 5])]]

/-! ## The frame -/

/-- The sixth slot: it is in use, the flag, and its height. -/
def slotAt : List UInt16 := [0x14, 0x1B, 0xD4]
def flagSlot : Cells := [(0x14, .set [1, 2, 3]), (0x1B, .set [0x30])]
/-- Rows 0 to 7 of the pole's columns, which `way` does not have. -/
def highRows : Cells := (rowsFrom 0).filter fun d => !(way.map (·.1)).contains d.1
def slidMap : Cells := way ++ highRows
def slidHead : Follow := { held := 0x77F :: slotAt ++ highRows.map (·.1) ++ wayHead.held }
def slidTail : Follow := { held := 0x77F :: slotAt ++ highRows.map (·.1) ++ gripCellsAt ++ wayHeld, loose := [(0x26, .set [0]), (0x27, .set [0])] }

def stSlid (ys : List UInt8) : Cells :=
  (0x0E, .set [4]) :: slotCells ++ [(0xCE, .set ys), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] ++ flagSlot ++ idle ++ slidMap
def lastSlid : List Box :=
  [midBox (sorted ([(0x0E, .set [4]), (0x1D, .set [3]), (0xCE, .set heights), (0x26, .set [0]), (0x27, .set [0])] ++ flagSlot ++ slotCells))
    (sorted ([(0x3EC, .set [0]), (0x3ED, .set [0]), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] ++ slidMap))]
def headCutsD4 (b : UInt8) : List (Play.Kind × Cut × Follow) := [(.must, pauseCut last.G, slidHead), (.gate, timersCut, slidHead), (.must, slidCut last b, slidHead)]
def tailCutsD4 : List (Play.Kind × Cut × Follow) := [(.must, flagCut last, slidTail), (.must, loadCutM, slidTail)]
/-- The heights with the button `b`. -/
def pressed (b : UInt8) : List UInt8 := heights.filter fun y => button y == b

def slidHeadHints : String := gripHeadHints ++ "track 14\ntrack 1b\n" ++ trackAll (idle ++ slidMap)
def slidTailHints : String :=
  let h := gripTailHints ++ "\ntrack 14\ntrack 1b\ntrack 1d\ntrack ce\n" ++ trackAll idle ++ Map.markHints ++ colHints ++ trackAll slidMap
  h ++ moreReads slidMap (last.text ++ h)
def slidWatch : List UInt16 := slidHead.held ++ slots
theorem slid_within : ([4, 0] : List UInt8).all (fun b => (slidHead.cells ++ (stSlid (pressed b)).map (·.1)).all slidWatch.contains) = true := by native_decide

/-- What stays around him, the map and the loader among it, is not his routine's, nor the timers', nor the flag's. -/
def slidSpare : List UInt16 := 0x77F :: slotAt ++ highRows.map (·.1) ++ [0x26, 0x27] ++ wayHeld ++ [0x45, 0x400, 0x700, 0x703, 0x70B, 0x71A, 0x71B, 0x71C, 0x71D, 0x746, 0x747, 0x74E, 0x759]
theorem slid_spare : (slidSpare.all fun a => decide (a < 0x800) && !inRanges slideRanges a && (a == 0x77F || !inRanges clockRanges a)) = true := by native_decide
theorem flag_spare : ((slidSpare ++ gripCellsAt).all fun a => decide (a < 0x800) && (a == 0xD4 || a == 0x0E || !inRanges flagRanges a)) = true := by native_decide
theorem high_spare : (highRows.all fun d => decide (d.1 < 0x800) && !inRanges loadRanges d.1) = true := by native_decide

end Smb.Level.Surface.Home
