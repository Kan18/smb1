import Smb.Level.Surface.BedKit
import Smb.Level.Surface.BedLoad
import Smb.Level.Surface.DueArea

/-! # What `bedWalk` and `bedNear` supply to a frame -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Stride

theorem bedWalk_last : bedWalk.lastCol = 202 := by native_decide
theorem bedNear_last : bedNear.lastCol = 202 := by native_decide
theorem bedWalk_end : bedWalk.listEnd = 0x62 := by native_decide
theorem bedNear_end : bedNear.listEnd = 0x62 := by native_decide
theorem bedWalk_loads : bedWalk.loadFits 11 = true := by native_decide
theorem bedNear_loads : bedNear.loadFits 0xFF = true := by native_decide
theorem bedWalk_spec : bedWalk.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem bedNear_spec : bedNear.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)

def bedWalkKit : bedWalk.Kit 0 3069 where
  lim := bedWalk_limits
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := bedWalk_move
  size := by native_decide
  push := bedWalk_push
  scroll := by native_decide
  free := by native_decide
  need := fun r => r 0x725 ≤ 11
  fits := fun _ h => ⟨_, bedWalk_loads, pageCells_mem h⟩
  loads := Area.loads bedWalk_loader
  keeps := by native_decide
  watch := True
  stage _ p := UInt8.le_iff_toNat_le.2 ((p trivial).page (n := 11) (by decide))
  room _ := by rw [bedWalk_last]; decide
  lane := 3155
  lane_ok := by decide
  downs := [3]
  downs_ok _ h := by simpa using h
  aim := noJoint bedWalk
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := sinkJoint bedWalk bedWalk_limits (by native_decide)
  sink_eff _ _ h := h
  sink_free _ := trivial
  alts := [[]]
  spots _ _ _ _ _ := ⟨[], List.mem_singleton.2 rfl, fun _ h => by cases h⟩
  dry r m := by
    have h : (gAt bedWalk.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

def bedNearKit : bedNear.Kit 2683 0 where
  lim := bedNear_limits
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := bedNear_move
  size := by native_decide
  push := bedNear_push
  scroll := by native_decide
  free := by native_decide
  need := fun _ => True
  fits := fun r _ => ⟨_, bedNear_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩
  loads := Area.loads bedNear_loader
  keeps := by native_decide
  watch := False
  stage _ _ := trivial
  room h := h.elim
  lane := 3155
  lane_ok := by decide
  downs := [3]
  downs_ok _ h := by simpa using h
  aim := noJoint bedNear
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := sinkJoint bedNear bedNear_limits (by native_decide)
  sink_eff _ _ h := h
  sink_free _ := trivial
  alts := bands
  spots _ low hi h s := in_bands low hi h s
  dry r m := by
    have h : (gAt bedNear.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

theorem bedWalk_low : (gAt bedWalk.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem bedNear_low : (gAt bedNear.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide

end Smb.Level.Surface.Bed
