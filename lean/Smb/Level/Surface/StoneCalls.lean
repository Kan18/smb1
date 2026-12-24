import Smb.Level.Surface.StoneKit
import Smb.Level.Surface.TendStep

/-!
# The loader and the stairs' stones, call by call

`stones i`: what is in rows 8 to 10 of the columns 182 to 191 behind `i` calls: the stairs' tiles in the columns that are drawn, up to call `lastStone`, where their cells are drawn over.
`calls_even`, `calls_odd`: a call takes `own i` with `stones i` to `own (i + 1)` with `stones (i + 1)`.
-/
namespace Smb.Level.Surface.Stone
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Void
open Map (writes Known)
open Home (taskOf low32 stairTile stairsAt)
open Tend (due32 poleCall starCall lastCall)

/-! ## Data of 1-1 -/

/-- Before call 120, which draws column 214 over column 182. -/
def lastStone : Nat := 112
/-- Rows 8 to 10 of column `c`. -/
def column (c : Nat) : Cells := [8, 9, 10].map fun r => (Map.place c r, stairTile c r)
/-- The columns of the stairs, and two behind them, that `i` calls have drawn. -/
def drawnCols (i : Nat) : List Nat := ((List.range 10).map (182 + ·)).filter fun c => c < 184 + (i + 3) / 4
def stones (i : Nat) : Cells := if lastStone < i then [] else (drawnCols i).flatMap column
/-- What call `i` adds. -/
def freshOf (i : Nat) : Cells := if i % 4 = 0 ∧ 184 + i / 4 ≤ 191 then column (184 + i / 4) else []

/-! ## The table -/

/-- Every slot, for the two calls that fill one. -/
def slotsOf (i : Nat) : List (UInt16 × UInt16) := if i = poleCall ∨ i = starCall then [0, 1, 2, 3, 4, 5].flatMap Map.slotOf else []
def callFams (i : Nat) : List Family :=
  let did := [none2 ++ Map.own (i + 1) ++ freshOf i, next6 ++ Map.own (i + 1) ++ freshOf i, none2 ++ Map.own i]
  if taskOf i ≠ 0 then [⟨writes i ++ slotsOf i, [⟨sorted (Map.own i ++ none2), did⟩]⟩]
  else [⟨[], [⟨sorted (Map.own i ++ none2 ++ [(0x73D, low32)]), [none2 ++ Map.own i]⟩]⟩,
    ⟨(0x73D, 0x73D) :: writes i ++ slotsOf i, [⟨sorted (Map.own i ++ none2 ++ [(0x73D, due32)]), did⟩]⟩]
/-- `Void.loader`, with rows 8 to 10 of all the columns. -/
def loaderH : String := ((cellLoader Map.mapHints []).replace "track 584 5a8" "track 580 5a8\ntrack 656 67f").replace "584-5a8" "580-5a8 656-67f"
def callsOk (k m : Nat) : Bool := (List.range lastCall).all fun i => i % m != k || void.familiesOk loaderH .top 0xAF6F 0xAF92 0xF9 (callFams i)
set_option maxRecDepth 100000 in
theorem calls_even : callsOk 0 2 = true := by native_decide
set_option maxRecDepth 100000 in
theorem calls_odd : callsOk 1 2 = true := by native_decide

end Smb.Level.Surface.Stone
