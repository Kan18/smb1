import Smb.Level.Surface.SweepKit

/-!
# The loader and row 7 of the columns 200 to 203, call by call

`skies i`: the cells of `swept` that `i` calls have drawn: empty. `calls_even`, `calls_odd`: a call takes `own i` to `own (i + 1)`, and the call that draws one of the columns leaves its cell empty.
-/
namespace Smb.Level.Surface.Sweep
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Void
open Map (writes Known)
open Home (taskOf low32)
open Tend (due32 lastCall)

/-- The cell of column `c`. -/
def cellOf (c : Nat) : UInt16 × VS := (Map.place c 7, .set [0])
def skies (i : Nat) : Cells := (([200, 201, 202, 203] : List Nat).filter fun c => c < 184 + (i + 3) / 4).map cellOf
/-- What call `i` adds. -/
def freshOf (i : Nat) : Cells := if i % 4 = 0 ∧ 200 ≤ 184 + i / 4 ∧ 184 + i / 4 ≤ 203 then [cellOf (184 + i / 4)] else []
theorem cells_are : (skies 156).map (·.1) = swept := by native_decide

def callFams (i : Nat) : List Family :=
  let did := [none2 ++ Map.own (i + 1) ++ freshOf i, next6 ++ Map.own (i + 1) ++ freshOf i, none2 ++ Map.own i]
  if taskOf i ≠ 0 then [⟨writes i ++ Stone.slotsOf i, [⟨sorted (Map.own i ++ none2), did⟩]⟩]
  else [⟨[], [⟨sorted (Map.own i ++ none2 ++ [(0x73D, low32)]), [none2 ++ Map.own i]⟩]⟩,
    ⟨(0x73D, 0x73D) :: writes i ++ Stone.slotsOf i, [⟨sorted (Map.own i ++ none2 ++ [(0x73D, due32)]), did⟩]⟩]
def callsOk (k m : Nat) : Bool := (List.range lastCall).all fun i => i % m != k || void.familiesOk Stone.loaderH .top 0xAF6F 0xAF92 0xF9 (callFams i)
set_option maxRecDepth 100000 in
theorem calls_even : callsOk 0 2 = true := by native_decide
set_option maxRecDepth 100000 in
theorem calls_odd : callsOk 1 2 = true := by native_decide

end Smb.Level.Surface.Sweep
