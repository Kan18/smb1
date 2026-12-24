import Smb.Level.Surface.TendLoad
import Smb.Level.Surface.CastleLoad

/-! # The loader's calls 0 to 155 in `tended`, and what each does to the sixth enemy slot: the table

`call i`: from `$AF6F` to `$AF92` with `own i` in front. Call `poleCall` puts the pole's flag into the sixth slot, at the top (`$30`); call `starCall` puts the star flag into the first free one, and that
is not the sixth if the fifth is free. The other calls touch no slot. -/
namespace Smb.Level.Surface.Tend
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed
open Map (own writes slotOf)
open Home (taskOf low32)

/-! ## Data of 1-1 -/

def poleCall : Nat := 56
def starCall : Nat := 80
/-- The sixth slot with the pole's flag at the top: in use, its kind, its height. -/
def flagged : Cells := [(0x14, .set [1, 2]), (0x1B, .set [0x30]), (0xD4, .set [0x30])]
/-- The fifth slot is free. -/
def fifth : Cells := [(0x13, .set [0])]

/-! ## The table -/

/-- 32 pixels or more are due. -/
def due32 : VS := .set ((List.range 0xE0).map fun n => (0x20 + n).toUInt8)
def slotsOf (i : Nat) : List (UInt16 × UInt16) := if i = poleCall then slotOf 5 else if i = starCall then [0, 1, 2, 3, 4].flatMap slotOf else []
def callPre (i : Nat) : Cells := if i = starCall then fifth else []
def callPost (i : Nat) : Cells := if i = poleCall then flagged else []
def callFams (i : Nat) : List Family :=
  let did := [none2 ++ own (i + 1) ++ callPost i, next6 ++ own (i + 1) ++ callPost i, none2 ++ own i ++ callPre i]
  if taskOf i ≠ 0 then [⟨writes i ++ slotsOf i, [⟨sorted (own i ++ none2 ++ callPre i), did⟩]⟩]
  else [⟨[], [⟨sorted (own i ++ none2 ++ callPre i ++ [(0x73D, low32)]), [none2 ++ own i ++ callPre i]⟩]⟩,
    ⟨(0x73D, 0x73D) :: writes i ++ slotsOf i, [⟨sorted (own i ++ none2 ++ callPre i ++ [(0x73D, due32)]), did⟩]⟩]

def callsOk (k m : Nat) : Bool := (List.range (lastCall - firstCall)).all fun i => i % m != k || tended.familiesOk (cellLoader Map.mapHints []) .top 0xAF6F 0xAF92 0xF9 (callFams i)
set_option maxRecDepth 100000 in
theorem calls_even : callsOk 0 2 = true := by native_decide
set_option maxRecDepth 100000 in
theorem calls_odd : callsOk 1 2 = true := by native_decide

end Smb.Level.Surface.Tend
