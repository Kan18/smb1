import Smb.Level.Surface.LullKit
import Smb.Level.Surface.BedCellsKits
import Smb.Level.Play.Smart

/-! # `lullWalk`, `lullSoon` and `lullLast` for the frames in which he is hurt and moves: the kits. No pipe can be entered there, so `sink` is `noJoint`. -/
namespace Smb.Level.Surface.Rest
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

theorem walk_move : lullWalk.stretchAt frameHints [8, 0xA] [] = true := by native_decide
theorem soon_move : lullSoon.stretchAt frameHints [8, 0xA] [] = true := by native_decide
theorem last_move : lullLast.stretchAt frameHints [8, 0xA] [] = true := by native_decide

def walkKit : lullWalk.Kit 0 3069 where
  lim := by native_decide
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := walk_move
  size := by native_decide
  push := by native_decide
  scroll := by native_decide
  free := by native_decide
  need := fun r => r 0x725 ≤ 11
  fits := fun _ h => ⟨_, walk_fits, pageCells_mem h⟩
  loads := Area.loads walk_loader
  keeps := by native_decide
  watch := True
  stage _ p := UInt8.le_iff_toNat_le.2 ((p trivial).page (n := 11) (by decide))
  room _ := by rw [walk_end.2]; decide
  lane := 3155
  lane_ok := by decide
  downs := []
  downs_ok _ h := absurd h List.not_mem_nil
  aim := noJoint lullWalk
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := noJoint lullWalk
  sink_eff _ _ h := h.elim
  sink_free _ := trivial
  alts := [[]]
  spots _ _ _ _ _ := ⟨[], List.mem_singleton.2 rfl, fun _ h => by cases h⟩
  dry r m := by
    have h : (gAt lullWalk.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

def soonKit : lullSoon.Kit 2683 3279 where
  lim := by native_decide
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := soon_move
  size := by native_decide
  push := by native_decide
  scroll := by native_decide
  free := by native_decide
  need := Map.Short
  fits := soon_need
  loads := soon_loads
  keeps := by native_decide
  watch := True
  stage _ p := Map.short_of (p trivial)
  room _ := by rw [soon_end.2]; decide
  lane := 3155
  lane_ok := by decide
  downs := []
  downs_ok _ h := absurd h List.not_mem_nil
  aim := noJoint lullSoon
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := noJoint lullSoon
  sink_eff _ _ h := h.elim
  sink_free _ := trivial
  alts := bands
  spots _ low hi h s := in_bands low hi h s
  dry r m := by
    have h : (gAt lullSoon.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

def lastKit : lullLast.Kit 2880 3567 where
  lim := by native_decide
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := last_move
  size := by native_decide
  push := by native_decide
  scroll := by native_decide
  free := by native_decide
  need := Bed.Tail
  fits := last_need
  loads := last_loads
  keeps := by native_decide
  watch := True
  stage _ p := tail_of (p trivial)
  room _ := by rw [last_end.2]; decide
  lane := 3155
  lane_ok := by decide
  downs := []
  downs_ok _ h := absurd h List.not_mem_nil
  aim := noJoint lullLast
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := noJoint lullLast
  sink_eff _ _ h := h.elim
  sink_free _ := trivial
  alts := bandsOf lastBands
  spots _ low hi h s := in_bandsOf lastBands_ok low hi h s
  dry r m := by
    have h : (gAt lullLast.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

end Smb.Level.Surface.Rest
