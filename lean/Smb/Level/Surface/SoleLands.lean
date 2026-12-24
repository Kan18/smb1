import Smb.Level.Surface.FairLists

/-!
# Down on the floor: the checks up to his sides

Row 11 of the block buffer is solid floor (`$54`): all 32 cells `soles` from about pixel 2760 on; before that the columns 184 to 191 (`$688` to `$68F`) may not be drawn yet, and
his feet must not be there. `spots` has a case for the first, and five for the second: his page even, or odd with his pixel left of `$74`; the even one split by which foot is over
the edge of the page. With `$CE` in `$B0` to `$B4`, not on his way up, he lands whatever is above the floor (`soleJ`, `$DCF6` to `$DD5E`), with one exception: a coin at his head ends the collision before his feet are looked at (`$DCC9`). So `browsC` asks
for no coin in rows 9 and 10. `$B15A` to `$DC64` is the call (`call_ok`), `$DC64` to `$DD5E` everything up to the landing (`feet_ok`); his sides are in `SoleSides`.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- A row of the block buffer, both halves. -/
def rowOf (k : Nat) : List UInt16 := (List.range 16).map (fun i => (0x500 + 16 * k + i).toUInt16) ++ (List.range 16).map fun i => (0x5D0 + 16 * k + i).toUInt16
def soles : List UInt16 := rowOf 11
/-- Where his head is then. -/
def brows : List UInt16 := rowOf 9 ++ rowOf 10
/-- The values the area allows, those with `p`: the solver keeps a cell only if it is known better than there. -/
def areaV (p : UInt8 → Bool) (a : UInt16) : VS := bytes fun u => (gAt Smb.Level.Surface.late.G a).mem u && p u
/-- Without columns 8 to 15 of the second half. -/
def soles24 : List UInt16 := soles.filter (· < 0x688)
/-- Without column 15 of the second half (191 of the level), which is drawn last. -/
def soles31 : List UInt16 := soles.filter (· != 0x68F)
/-- The cells with floor, and his place (`$6D`, `$86`) if it matters. -/
structure Spot where
  floor : List UInt16
  place : Cells
def evenV : VS := areaV (· &&& 1 == 0) 0x6D
def spots : Array Spot := #[⟨soles, []⟩, ⟨soles24, [(0x6D, areaV (· &&& 1 == 1) 0x6D), (0x86, areaV (· < 0x74) 0x86)]⟩, ⟨soles24, [(0x6D, evenV), (0x86, areaV (· < 0x80) 0x86)]⟩,
  ⟨soles24, [(0x6D, evenV), (0x86, areaV (fun u => 0x80 ≤ u && u < 0xF4) 0x86)]⟩,
  ⟨soles24, [(0x6D, evenV), (0x86, areaV (fun u => 0xF4 ≤ u && u < 0xFD) 0x86)]⟩, ⟨soles24, [(0x6D, evenV), (0x86, areaV (0xFD ≤ ·) 0x86)]⟩,
  ⟨soles31, [(0x6D, areaV (· &&& 1 == 1) 0x6D), (0x86, areaV (· < 0xC0) 0x86)]⟩]
def spot (k : Fin 7) : Spot := spots[k.val]
def Spot.cells (q : Spot) : Cells := q.floor.map (fun a => (a, .set [0x54])) ++ q.place
/-- The area's tiles without the coins. -/
def noCoin : UInt16 → VS := areaV fun u => u != 0xC2 && u != 0xC3
def browsC : Cells := brows.map fun a => (a, noCoin a)
/-- In the floor, by 4 pixels at most, and not on his way up. -/
def sunkC : Cells := [(0xCE, .set [0xB0, 0xB1, 0xB2, 0xB3, 0xB4]), (0x9F, bytes (· < 0x80))]
/-- Landed. -/
def floorC : Cells := [(0x0E, .set [8]), (0x1D, .set [0]), (0x9F, .set [0]), (0xCE, .set [0xB0]), (0x433, .set [0])]
def adderC : Cells := [(0xEB, .set [0, 7, 0xE])]

def hexS (a : UInt16) : String := String.ofList (Nat.toDigits 16 a.toNat)
def tracks (l : List UInt16) : String := "\n" ++ String.join (l.map fun a => "track " ++ hexS a ++ "\n")
/-- The tile a probe finds is known with the cell it was read from. -/
def probes (l : List String) : String := String.join (l.map fun f => "reads " ++ f ++ " 0-7ff\npsplita " ++ f ++ "\npsplity " ++ f ++ "\n")

/-! ## His feet -/

def soleReq (k : Fin 7) : Cells := (spot k).cells ++ (0x0E, .set [8]) :: adderC ++ sunkC
def soleFam (k : Fin 7) : List Family := [⟨landW, [⟨sorted (soleReq k), [floorC]⟩]⟩]
def soleHints : String := headHints ++ tracks ([0xEB, 0xCE, 1, 2, 6, 5, 0x6D, 0x86] ++ soles) ++ probes ["e3e9", "e3e8", "e3ec", "e3f0"] ++ "reads dee8 0-1 b e\n"
theorem sole_ok : ∀ k, late.familiesOk soleHints .top 0xDCF6 0xDD5E 0xF5 (soleFam k) = true := by native_decide
def soleJ (k : Fin 7) : Joint late := stretchJoint late (sole_ok k) landW (soleReq k) [floorC] (by revert k; native_decide) (by decide) (fun _ => True) fun _ _ _ h =>
  ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, fun d hd => h d (mem_sorted hd)⟩

/-! ## From the call to there -/

/-- `flying`, and `$1D` stays. -/
def floorW : Follow := { held := 0x1D :: flying.held }

/-- What `$DC64` returns to. -/
def retC : Cells := [(0x1F6, .set [0x5C]), (0x1F7, .set [0xB1])]
def nearC (k : Fin 7) : Cells := (spot k).cells ++ browsC ++ (0x0E, .set [8]) :: (0xB5, .set [1]) :: stateC ++ sunkC ++ homeC ++ bodyC
def sideC : Cells := (0xB5, .set [1]) :: floorC ++ adderC ++ homeC ++ bodyC ++ retC
def callHints : String := headHints ++ tracks ([0xEB, 0xCE, 0x9F, 6, 2, 0x6D, 0x86] ++ soles ++ brows) ++ probes ["e3e9"]

def jsrOk (k : Fin 7) : Bool := late.tripOk callHints (some (0xDC64, [{ extEntry 0xDC64 0xF5 with cells := sorted (nearC k ++ retC) }])) none flying (cuts2 (A := late) [])
  [{ extEntry 0xB15A 0xF7 with cells := sorted (nearC k) }] []
def feet (k : Fin 7) : List (Station late) := [(.must, soleJ k, floorW)]
def feetOk (k : Fin 7) : Bool := late.tripOk callHints (some (0xDD5E, [{ extEntry 0xDD5E 0xF5 with cells := sorted sideC }])) none flying (cuts2 (feet k))
  [{ extEntry 0xDC64 0xF5 with cells := sorted (nearC k ++ retC) }] []
theorem call_ok : ∀ k, jsrOk k = true := by native_decide
theorem feet_ok : ∀ k, feetOk k = true := by native_decide

end Smb.Level.Surface.Falling
