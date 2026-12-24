import Smb.Level.Surface.Walk

/-!
# What `walk` supplies to a frame
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.SpeedLink (HC hc)


def walkKit : walk.Kit 0 3069 where
  lim := walk_limits
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := by native_decide
  size := by native_decide
  push := walk_push
  scroll := by native_decide
  free := by native_decide
  need := fun r => r 0x725 ≤ 11
  fits := fun _ h => ⟨_, walk_loads, pageCells_mem h⟩
  loads := Area.loads walk_loader
  keeps := by native_decide
  watch := True
  stage _ p := UInt8.le_iff_toNat_le.2 ((p trivial).page (n := 11) (by decide))
  room _ := by rw [walk_last]; decide
  lane := 3155
  lane_ok := by decide
  downs := [3]
  downs_ok _ h := by simpa using h
  aim := noJoint walk
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := sinkJoint walk walk_limits (by native_decide)
  sink_eff _ _ h := h
  sink_free _ := trivial
  alts := [[]]
  spots _ _ _ _ _ := ⟨[], List.mem_singleton.2 rfl, fun _ h => by cases h⟩
  dry r m := by
    have h : (gAt walk.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

end Smb.Level.Surface
