import Smb.Level.Surface.WalkKit
import Smb.Level.Surface.NearKit

/-!
# 1-1's surface without a coin to take

A coin's tile (`$C2`) in the block buffer matters to the loader: he who takes it leaves `$773` = 6 behind (`RemoveCoin_Axe`), and the loader is skipped for that
frame. `walk` and `near` allow the tile in every cell. No object of the surface draws one, and a block that is hit puts back what it was or an empty one, so
`dryWalk` and `dryNear` are the same areas with the tile left out.
-/
namespace Smb.Level.Surface.Due
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

/-- The text of an area with no coin's tile in the block buffer and in the two cells of a block that was hit. -/
def dryText (s : String) : String := s.replace " c0-c2 c4" " c0-c1 c4"
def dryWalk : Area := .ofText (dryText walkText)
def dryNear : Area := .ofText (dryText nearText)

/-- The cells with a metatile: the block buffer, and `Block_Metatile` of the two blocks. -/
def tileCells : List UInt16 := [0x3E8, 0x3E9] ++ (List.range 0x1A0).map fun i => 0x500 + i.toUInt16
theorem dry_walk : (tileCells.all fun a => !(gAt dryWalk.G a).mem 0xC2) = true := by native_decide
theorem dry_near : (tileCells.all fun a => !(gAt dryNear.G a).mem 0xC2) = true := by native_decide

set_option maxRecDepth 100000 in
theorem dryWalk_loader : dryWalk.routineOk walkLoaderHints 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem dryNear_loader : dryNear.routineOk nearLoaderHints 0xAF92 0xF9 = true := by native_decide
theorem dryWalk_limits : dryWalk.limitsOk = true := by native_decide
theorem dryNear_limits : dryNear.limitsOk = true := by native_decide
theorem dryWalk_push : dryWalk.pushOk = true := by native_decide
theorem dryNear_push : dryNear.pushOk = true := by native_decide
theorem dryWalk_last : dryWalk.lastCol = 202 := by native_decide
theorem dryNear_last : dryNear.lastCol = 202 := by native_decide
theorem dryWalk_end : dryWalk.listEnd = 0x62 := by native_decide
theorem dryNear_end : dryNear.listEnd = 0x62 := by native_decide
theorem dryWalk_loads : dryWalk.loadFits 11 = true := by native_decide
theorem dryNear_loads : dryNear.loadFits 0xFF = true := by native_decide
theorem dryWalk_spec : dryWalk.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem dryNear_spec : dryNear.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)

def dryWalkKit : dryWalk.Kit 0 3069 where
  lim := dryWalk_limits
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := by native_decide
  size := by native_decide
  push := dryWalk_push
  scroll := by native_decide
  free := by native_decide
  need := fun r => r 0x725 ≤ 11
  fits := fun _ h => ⟨_, dryWalk_loads, pageCells_mem h⟩
  loads := Area.loads dryWalk_loader
  keeps := by native_decide
  watch := True
  stage _ p := UInt8.le_iff_toNat_le.2 ((p trivial).page (n := 11) (by decide))
  room _ := by rw [dryWalk_last]; decide
  lane := 3155
  lane_ok := by decide
  downs := [3]
  downs_ok _ h := by simpa using h
  aim := noJoint dryWalk
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := sinkJoint dryWalk dryWalk_limits (by native_decide)
  sink_eff _ _ h := h
  sink_free _ := trivial
  alts := [[]]
  spots _ _ _ _ _ := ⟨[], List.mem_singleton.2 rfl, fun _ h => by cases h⟩
  dry r m := by
    have h : (gAt dryWalk.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

def dryNearKit : dryNear.Kit 2683 0 where
  lim := dryNear_limits
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := by native_decide
  size := by native_decide
  push := dryNear_push
  scroll := by native_decide
  free := by native_decide
  need := fun _ => True
  fits := fun r _ => ⟨_, dryNear_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩
  loads := Area.loads dryNear_loader
  keeps := by native_decide
  watch := False
  stage _ _ := trivial
  room h := h.elim
  lane := 3155
  lane_ok := by decide
  downs := [3]
  downs_ok _ h := by simpa using h
  aim := noJoint dryNear
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := sinkJoint dryNear dryNear_limits (by native_decide)
  sink_eff _ _ h := h
  sink_free _ := trivial
  alts := bands
  spots _ low hi h s := in_bands low hi h s
  dry r m := by
    have h : (gAt dryNear.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

theorem dryWalk_start : dryWalk.startOk allCells = true := by native_decide
theorem dryWalk_low : (gAt dryWalk.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem dryNear_start : dryNear.startOk allCells = true := by native_decide
theorem dryNear_low : (gAt dryNear.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide

end Smb.Level.Surface.Due
