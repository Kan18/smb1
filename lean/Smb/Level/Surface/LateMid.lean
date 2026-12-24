import Smb.Level.Surface.LateKit

/-! # The short ways between the stretches of the slots -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def bodyBox (pc : UInt16) : Box := { extEntry pc 0xF9 with cells := sorted bodyC }
/-- In slot `k`'s turn at `pc`, with the stack at `s`. -/
def turnBox (pc : UInt16) (s : UInt8) (k : Foe) (l : Cells) : Box := { extEntry pc s with x := .set [k.x], cells := sorted (l ++ turnC k) }
/-- `C047` returns to `$AF08`. -/
def backC : Cells := [(0x1F8, .set [0x07]), (0x1F9, .set [0xAF])]
/-- Everything that is said of the slots. -/
def allKept : Follow := { held := wholeOf 0 ++ wholeOf 1 ++ looks }

set_option maxRecDepth 100000 in
theorem mid_first : late.tripOk (turnR []) (some (0xAF05, [turnBox 0xAF05 0xF9 0 []])) none allKept [] [bodyBox 0xAF01] [] = true := by native_decide
set_option maxRecDepth 100000 in
/-- From one turn to the next. -/
theorem mid_next : ([0, 1, 2, 3, 4] : List Foe).all (fun k =>
    late.tripOk (turnR []) (some (0xAF05, [turnBox 0xAF05 0xF9 (k + 1) []])) none allKept [] [turnBox 0xAF08 0xF9 k []] []) = true := by native_decide
set_option maxRecDepth 100000 in
/-- Into `$C8E0` with a live goomba. -/
theorem mid_in : ([0, 1] : List Foe).all (fun k =>
    late.tripOk (turnR [k.val]) (some (0xC8E0, [turnBox 0xC8E0 0xF7 k backC])) none allKept [] [turnBox 0xAF05 0xF9 k (liveC k)] []) = true := by native_decide
set_option maxRecDepth 100000 in
/-- The return at `$D6D5`. -/
theorem mid_back : ([0, 1] : List Foe).all (fun k =>
    late.tripOk (turnR []) (some (0xAF08, [turnBox 0xAF08 0xF9 k []])) none allKept [] [turnBox 0xD6D5 0xF7 k backC] []) = true := by native_decide

/-- What is kept while slot `k` moves: the joint at `$BF02` says what becomes of its place. -/
def moveKept (k : Foe) : Follow := { held := looks ++ wholeOf (1 - k) ++ placeOf k }
#print axioms mid_first
#print axioms mid_next
#print axioms mid_in
#print axioms mid_back

end Smb.Level.Surface
