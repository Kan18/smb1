import Smb.Level.Surface.LateOwnWays
import Smb.Level.Surface.LateTail
import Smb.Level.Surface.LateOwnDead0

/-!
# From the last turn to the end of the frame, piece by piece

Each piece runs from one call of `GameEngine` to the next and keeps Mario's cells (`keeps`) and all that is said of the slots 0 to 5 (`allKept`). The ones
that need something: the misc objects (no hammer), the flagpole's routine and the game timer (`$0E`, and time left).
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def but (l : List UInt16) : List UInt16 := ownAll.held.filter fun a => !l.contains a

/-- `$AF08`, behind the sixth turn: the floating numbers. -/
theorem own_floatey : pieceOk lightR 0xAF08 0xAF10 (.set [(5 : Foe).x]) .top ownAll.held (turnC 5) bodyC = true := by native_decide
/-- Offscreen bits, place on the screen, drawing. -/
theorem own_draw : pieceOk lightR 0xAF10 0xAF1C .top .top ownAll.held bodyC bodyC = true := by native_decide
/-- The bumped blocks. -/
theorem own_blocks : pieceOk lightR 0xAF1C 0xAF29 .top .top ownAll.held bodyC bodyC = true := by native_decide
/-- The cannons and the whirlpools: there are none. -/
theorem own_whirl : pieceOk lightR 0xAF2C 0xAF32 .top .top ownAll.held bodyC bodyC = true := by native_decide
/-- The colours, the music, and the buttons put away. -/
theorem own_colour : pieceOk lightR 0xAF38 0xAF67 .top .top ownAll.held bodyC bodyC = true := by native_decide

/-! ## The misc objects: a coin's state goes up to `$2F` and then to 0 -/

def lowCoin (last : Bool) : VS := if last then .set [0x2F] else .set ((List.range 0x2F).map Nat.toUInt8)
def anyCoin : VS := .set ((List.range 0x30).map Nat.toUInt8)
def coinPre (a b c : Bool) : Cells := [(0x30, lowCoin a), (0x31, lowCoin b), (0x32, lowCoin c)]
def lowC : Cells := [(0x30, anyCoin), (0x31, anyCoin), (0x32, anyCoin)]
theorem own_misc : [false, true].all (fun a => [false, true].all fun b => [false, true].all fun c =>
    pieceOk (lightR ++ "track 30 32\n") 0xAF29 0xAF2C .top .top (but coinCells) (bodyC ++ coinPre a b c) (bodyC ++ lowC)) = true := by native_decide

/-! ## The flagpole's routine and the game timer -/

def gripEnd : Cells := [(0x0E, .set [4, 5])]
/-- On the pole `$0E` can become 5, when the flag is down or he is; nothing else of him changes. -/
theorem own_flag_grip : pieceOk lightR 0xAF32 0xAF35 .top .top (but [0x0E]) (bodyC ++ gripC) (bodyC ++ gripEnd) = true := by native_decide
theorem own_flag_ctrl : pieceOk lightR 0xAF32 0xAF35 .top .top ownAll.held (bodyC ++ ctrlC) bodyC = true := by native_decide
/-- The timer runs only while `$0E` is 8 or more. -/
theorem own_timer_grip : pieceOk lightR 0xAF35 0xAF38 .top .top ownAll.held (bodyC ++ gripEnd) bodyC = true := by native_decide
theorem own_timer_wait : pieceOk lightR 0xAF35 0xAF38 .top .top ownAll.held (bodyC ++ ctrlC ++ [(0x787, notIn [0])]) bodyC = true := by native_decide
def digit (one : Bool) : VS := .set (if one then [1, 2, 3, 4, 5, 6, 7, 8, 9] else [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
def digitsC (a b c : Bool) : Cells := [(0x7F8, digit a), (0x7F9, digit b), (0x7FA, digit c)]
/-- It goes down by one unit, and `$787` starts again. -/
theorem own_timer_unit : [digitsC true false false, digitsC false true false, digitsC false false true].all (fun q =>
    pieceOk (lightR ++ "track 7f8 7fa\n") 0xAF35 0xAF38 .top .top (but (0x787 :: timeCells)) (bodyC ++ ctrlC ++ [(0x787, .set [0])] ++ q) bodyC) = true := by native_decide

/-! ## The end, with the loader -/

def ownEnd : List (Station late) := [(.opt, lateLoadJ, ownAll)]
set_option maxRecDepth 100000 in
theorem own_end : late.tripOk lightR none none ownAll (cuts2 ownEnd) [bodyBox 0xAF67] [] = true := by native_decide

end Smb.Level.Surface
