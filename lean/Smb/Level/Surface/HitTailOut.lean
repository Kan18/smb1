import Smb.Level.Surface.HitTail

/-!
# The pieces of the tail in which he can be hurt, and the pieces when he is out of control

A hammer (`$AF29`) and the end of the game timer (`$AF35`) reach `ForceInjury`. A thrown hammer also clears bit 3 of the state of the enemy that threw it, and
the analysis sees slot 0 there: its state is followed as a set (`states`), or not at all when the slot is empty or holds the flag.
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def ctrlBox (pc : UInt16) (l : Cells) : Box := { extEntry pc 0xF9 with cells := sorted (l ++ bodyC) }

/-! ## The game timer -/

def tailBefore : Follow := { held := his.filter (· != 0x0E) ++ allKept.held, loose := outC }
def gone : Follow := away allKept.held
set_option maxRecDepth 100000 in
theorem tail_timer : late.tripOk lightR (some (0xAF38, [bodyBox 0xAF38])) none tailBefore (cuts2 (leaves gone)) [ctrlBox 0xAF35 ctrlC] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem out_timer : late.tripOk lightR (some (0xAF38, [bodyBox 0xAF38])) none gone (cuts2 (leaves gone)) [ctrlBox 0xAF35 outC] [] = true := by native_decide

/-! ## The misc objects -/

/-- As `outFam`, for a call one level deeper: the return address at `$1F4` is kept. -/
def outW3 : List (UInt16 × UInt16) := [(0, 7), (0x0E, 0x0E), (0x1D, 0x1D), (0x9F, 0x9F), (0x1E0, 0x1F3), (0x747, 0x747), (0x775, 0x775)]
def outFam3 : List Family := [⟨outW3, [⟨[], [outC]⟩]⟩]
def outOk3 (pc e : UInt16) : Bool := late.familiesOk headHints .top pc e 0xF3 outFam3
theorem hurt3 : outOk3 0xD944 0xD955 = true := by native_decide
theorem kill3 : outOk3 0xD95D 0xD955 = true := by native_decide
def outJ3 {pc e : UInt16} (h : outOk3 pc e = true) : Joint late := stretchJoint late h outW3 [] [outC] (by native_decide) (by decide) (fun _ => True)
  fun _ _ _ h => ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩

/-- The state of slot 0: walking or stunned, flat, defeated. -/
def states : List VS := [.set [0, 1, 2, 3], .set [4], .set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]]
def allBut0 : List UInt16 := allKept.held.filter (· != 0x1E)
/-- `l`: what is said of slot 0's state. -/
def awaySoft (l : Cells) : Follow := { held := allBut0, loose := outC ++ l }
def tailSoft (l : Cells) : Follow := { held := his.filter (· != 0x0E) ++ allBut0, loose := outC ++ l }
def hammer (l : Cells) : List (Station late) := [(.opt, outJ3 hurt3, awaySoft l), (.opt, outJ3 kill3, awaySoft l)]
/-- There are three misc objects. -/
def hammers (l : Cells) : List (Station late) := hammer l ++ (hammer l ++ hammer l)
def softs : List Cells := [] :: states.map fun v => [(0x1E, v)]
def miscOk (m : Follow) (l pre : Cells) : Bool :=
  late.tripOk lightR (some (0xAF2C, [bodyBox 0xAF2C])) none m (cuts2 (hammers l)) [ctrlBox 0xAF29 (pre ++ l)] []
set_option maxRecDepth 100000 in
theorem tail_misc : softs.all (fun l => miscOk (tailSoft l) l ctrlC) = true := by native_decide
set_option maxRecDepth 100000 in
theorem out_misc : softs.all (fun l => miscOk (awaySoft l) l outC) = true := by native_decide

/-! ## The other two pieces out of control -/

def drawKeeps : List UInt16 := ownAll.held.filter (· != 0x70B)
theorem out_draw : Surface.pieceOk lightR 0xAF10 0xAF1C .top .top drawKeeps bodyC bodyC = true := by native_decide
theorem out_flag : pieceOk 0xAF32 0xAF35 .top (bodyC ++ outC) bodyC = true := by native_decide

end Smb.Level.Surface.Hits
