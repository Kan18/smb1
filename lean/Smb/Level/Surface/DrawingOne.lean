import Smb.Level.Surface.DrawingWays
import Smb.Level.Surface.SweepSet

/-!
# `Stoned` and `Swept` of 1-1 as instances of `Drawing`

`stone`, `sweep`: the data. All checks of a frame and of the loader's calls are those that are there already (`Stone.*`, `Sweep.*`); new are only four short ones over lists (`*_kept`, `*_saved`, `*_lists`).
-/
namespace Smb.Level.Surface.Pictures
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Bed Void Stride

variable {r : Ram}

/-! ## The data -/

/-- Rows 8 to 10 of the stairs. -/
def stone : Drawing where
  last := Tend.lastCall
  own := Map.own
  task := Home.taskOf
  vals := Stone.stones
  fresh := Stone.freshOf
  writes i := Map.writes i ++ Stone.slotsOf i
  ranges := Tend.callRanges
  held := Stone.more
  soft := []
/-- Row 7 of the columns 200 to 203: a frame may put 0 there. -/
def sweep : Drawing where
  last := Tend.lastCall
  own := Map.own
  task := Home.taskOf
  vals := Sweep.skies
  fresh := Sweep.freshOf
  writes i := Map.writes i ++ Stone.slotsOf i
  ranges := Tend.callRanges
  held := Sweep.more
  soft := Sweep.swept.map fun a => (a, .set [0])

/-- **They say what is carried in 1-1's proof.** -/
theorem stoned_iff : Stone.Stoned r ↔ stone.Holds r := Iff.rfl
theorem past_iff {r r' : Ram} : Stone.Past r r' ↔ stone.Past r r' := Iff.rfl
theorem swept_iff : Sweep.Swept r ↔ sweep.Holds r := Iff.rfl

/-! ## The loader's turn -/

theorem stone_kept : stone.keptOk = true := by native_decide
theorem sweep_kept : sweep.keptOk = true := by native_decide
theorem stone_saved : stone.savedOk = true := by native_decide
theorem sweep_saved : sweep.savedOk = true := by native_decide

theorem stone_fams (i : Nat) : stone.fams i = Stone.callFams i := rfl
theorem sweep_fams (i : Nat) : sweep.fams i = Sweep.callFams i := rfl

theorem stone_turn : stone.Turn void where
  inj hi hj o o' := Sweep.same_state hi hj o o'
  placed := Stone.placed_in
  calls i h := ⟨Stone.loaderH, by rw [stone_fams]; exact Stone.calls_ok h⟩
  within := Stone.fams_within
  say := Stone.stones_say
  kept := stone_kept
  saved := stone_saved
theorem sweep_turn : sweep.Turn void where
  inj hi hj o o' := Sweep.same_state hi hj o o'
  placed := Stone.placed_in
  calls i h := ⟨Stone.loaderH, by rw [sweep_fams]; exact Sweep.calls_ok h⟩
  within := Sweep.fams_within
  say := Sweep.skies_say
  kept := sweep_kept
  saved := sweep_saved

/-! ## The frame -/

def stoneF : stone.Frame void where
  quiet := []
  base := Void.firsts
  way := Void.way
  mids := lastRoam
  turn := stone_turn
  lim := limits
  ext := void_ext
  low := Void.low
  hint := _
  check := Stone.stone_tail
def sweepF : sweep.Frame void where
  quiet := Sweep.quiet
  base := Void.firsts
  way := Void.way
  mids := Sweep.mids
  turn := sweep_turn
  lim := limits
  ext := void_ext
  low := Void.low
  hint := _
  check := Sweep.sweep_tail

theorem stone_lists : stoneF.listsOk = true := by native_decide
theorem sweep_lists : sweepF.listsOk = true := by native_decide
theorem stone_firsts : stoneF.firsts = Stone.firsts := by
  show Void.firsts ++ (Stone.more ++ []) = _
  rw [List.append_nil]; rfl
theorem sweep_firsts : sweepF.firsts = Sweep.firsts := rfl

theorem stone_soon : Drawing.Checks stoneF soonK :=
  ⟨soon_lim_spec.trans void_spec.symm, soonV_void, soon_ext, stone_lists, by rw [stone_firsts]; exact Stone.soon_start, ⟨nearHints, by rw [stone_firsts]; exact Stone.soon_gate⟩,
    ⟨_, Stone.soon_plays⟩, ⟨_, Stone.soon_moves⟩, ⟨_, Stone.soon_sizes⟩, ⟨_, Stone.soon_lies⟩⟩
theorem stone_last : Drawing.Checks stoneF lastK :=
  ⟨last_lim_spec.trans void_spec.symm, lastV_void, last_ext, stone_lists, by rw [stone_firsts]; exact Stone.last_start, ⟨nearHints, by rw [stone_firsts]; exact Stone.last_gate⟩,
    ⟨_, Stone.last_plays⟩, ⟨_, Stone.last_moves⟩, ⟨_, Stone.last_sizes⟩, ⟨_, Stone.last_lies⟩⟩
theorem sweep_soon : Drawing.Checks sweepF Sweep.soonP :=
  ⟨soon_lim_spec.trans void_spec.symm, soonV_void, soon_ext, sweep_lists, by rw [sweep_firsts]; exact Sweep.soon_start, ⟨nearHints, by rw [sweep_firsts]; exact Sweep.soon_gate⟩,
    ⟨_, Sweep.soon_plays⟩, ⟨_, Sweep.soon_moves⟩, ⟨_, Sweep.soon_sizes⟩, ⟨_, Sweep.soon_lies⟩⟩
theorem sweep_last : Drawing.Checks sweepF lastK :=
  ⟨last_lim_spec.trans void_spec.symm, lastV_void, last_ext, sweep_lists, by rw [sweep_firsts]; exact Sweep.last_start, ⟨nearHints, by rw [sweep_firsts]; exact Sweep.last_gate⟩,
    ⟨_, Sweep.last_plays⟩, ⟨_, Sweep.last_moves⟩, ⟨_, Sweep.last_sizes⟩, ⟨_, Sweep.last_lies⟩⟩

end Smb.Level.Surface.Pictures
