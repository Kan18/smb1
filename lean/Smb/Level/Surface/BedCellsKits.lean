import Smb.Level.Surface.BedCellsKit
import Smb.Level.Surface.BedCellsLoad
import Smb.Level.Surface.MapKit

/-! # What `cellWalk`, `cellSoon` and `cellLast` supply to a frame -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Stride
open Smb.Bound.SpeedLink (HC hc)

/-! ## His place in bands, from a list -/

/-- Bands of his place: each a page and the first and last pixel in it. -/
def bandsOf (l : List (UInt8 × UInt8 × UInt8)) : List Cells := l.map fun b => [(0x6D, .set [b.1]), (0x86, bytes (Play.within b.2.1 b.2.2))]
/-- They cover the pixels from `s0 - 1` to before `lane`. -/
def bandsOk (l : List (UInt8 × UInt8 × UInt8)) (s0 lane : Nat) : Bool :=
  decide (0 < s0 ∧ lane ≤ 65535) && (List.range lane).all fun x => decide (x + 1 < s0) || l.any fun b => decide (x / 256 = b.1.toNat ∧ b.2.1.toNat ≤ x % 256 ∧ x % 256 ≤ b.2.2.toNat)

theorem in_bandsOf {l : List (UInt8 × UInt8 × UInt8)} {s0 lane : Nat} (ok : bandsOk l s0 lane = true) {y : Ram} (low : s0 ≤ Scroll.screen y) (hi : Scroll.screen y < 0xFF00)
    (h : place y = 65535 ∨ place y < lane) (s : shown (hc y) = true) : ∃ c ∈ bandsOf l, ∀ d ∈ c, d.2.mem (y d.1) = true := by
  simp only [bandsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true] at ok
  obtain ⟨⟨p0, _⟩, ok⟩ := ok
  have a := place_split y
  have b := shown_right s (by omega) hi
  have h : place y < lane := by omega
  have hx := (y 0x86).toNat_lt
  obtain ⟨b, hb, e, l1, l2⟩ := (ok _ h).resolve_left (by omega)
  refine ⟨_, List.mem_map.2 ⟨b, hb, rfl⟩, fun d hd => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · have : y 0x6D = b.1 := UInt8.toNat_inj.1 (by omega)
    simp [VS.mem, this]
  · have l1 : b.2.1.toNat ≤ (y 0x86).toNat := by omega
    have l2 : (y 0x86).toNat ≤ b.2.2.toNat := by omega
    exact mem_bytes.2 (within_iff.2 ⟨l1, l2⟩)

namespace Bed

theorem cellWalk_last : cellWalk.lastCol = 202 := by native_decide
theorem cellWalk_end : cellWalk.listEnd = 0x62 := by native_decide
theorem cellSoon_last : cellSoon.lastCol = 224 := by native_decide
theorem cellLast_last : cellLast.lastCol = 224 := by native_decide
theorem cellSoon_end : cellSoon.listEnd = 0xFF := by native_decide
theorem cellLast_end : cellLast.listEnd = 0xFF := by native_decide
theorem cellWalk_loads : cellWalk.loadFits 11 = true := by native_decide
theorem cellSoon_fits : ([Map.part1, Map.part2].all fun cs => cellSoon.loadFitsAt cs) = true := by native_decide
theorem cellLast_fits : ([tail1, tail2].all fun cs => cellLast.loadFitsAt cs) = true := by native_decide
theorem cellWalk_spec : cellWalk.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem cellSoon_spec : cellSoon.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem cellLast_spec : cellLast.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)

def cellWalkKit : cellWalk.Kit 0 3069 where
  lim := cellWalk_limits
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := cellWalk_move
  size := by native_decide
  push := cellWalk_push
  scroll := by native_decide
  free := by native_decide
  need := fun r => r 0x725 ≤ 11
  fits := fun _ h => ⟨_, cellWalk_loads, pageCells_mem h⟩
  loads := Area.loads cellWalk_loader
  keeps := by native_decide
  watch := True
  stage _ p := UInt8.le_iff_toNat_le.2 ((p trivial).page (n := 11) (by decide))
  room _ := by rw [cellWalk_last]; decide
  lane := 3155
  lane_ok := by decide
  downs := [3]
  downs_ok _ h := by simpa using h
  aim := noJoint cellWalk
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := sinkJoint cellWalk cellWalk_limits (by native_decide)
  sink_eff _ _ h := h
  sink_free _ := trivial
  alts := [[]]
  spots _ _ _ _ _ := ⟨[], List.mem_singleton.2 rfl, fun _ h => by cases h⟩
  dry r m := by
    have h : (gAt cellWalk.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

theorem soon_need (r : Ram) (h : Map.Short r) : ∃ cs, cellSoon.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true := by
  have f := List.all_eq_true.1 cellSoon_fits
  rcases h with h | ⟨h1, h2⟩
  · refine ⟨Map.part1, f _ List.mem_cons_self, fun d hd => ?_⟩
    rw [List.mem_singleton.1 hd]; exact Map.low_mem h
  · refine ⟨Map.part2, f _ (List.mem_cons_of_mem _ List.mem_cons_self), fun d hd => ?_⟩
    simp only [Map.part2, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h1]
    · exact Map.low_mem h2

/-- The loader is before column 223. -/
def Tail (r : Ram) : Prop := (r 0x725).toNat ≤ 12 ∨ r 0x725 = 13 ∧ (r 0x726).toNat ≤ 14

theorem tail_of {fin : UInt8} {r : Ram} (p : Behind fin 3567 r) : Tail r := by
  have := p.2
  unfold ahead Smb.Sum.column at this
  by_cases h : (r 0x725).toNat ≤ 12
  · exact .inl h
  · exact .inr ⟨UInt8.toNat_inj.1 (show _ = 13 by omega), by omega⟩

theorem last_need (r : Ram) (h : Tail r) : ∃ cs, cellLast.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true := by
  have f := List.all_eq_true.1 cellLast_fits
  rcases h with h | ⟨h1, h2⟩
  · refine ⟨tail1, f _ List.mem_cons_self, fun d hd => ?_⟩
    rw [List.mem_singleton.1 hd]; exact Map.low_mem h
  · refine ⟨tail2, f _ (List.mem_cons_of_mem _ List.mem_cons_self), fun d hd => ?_⟩
    simp only [tail2, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h1]
    · exact Map.low_mem h2

def cellSoonKit : cellSoon.Kit 2683 3279 where
  lim := cellSoon_limits
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := cellSoon_move
  size := by native_decide
  push := cellSoon_push
  scroll := by native_decide
  free := by native_decide
  need := Map.Short
  fits := soon_need
  loads := cellSoon_loads
  keeps := by native_decide
  watch := True
  stage _ p := Map.short_of (p trivial)
  room _ := by rw [cellSoon_last]; decide
  lane := 3155
  lane_ok := by decide
  downs := [3]
  downs_ok _ h := by simpa using h
  aim := noJoint cellSoon
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := sinkJoint cellSoon cellSoon_limits (by native_decide)
  sink_eff _ _ h := h
  sink_free _ := trivial
  alts := bands
  spots _ low hi h s := in_bands low hi h s
  dry r m := by
    have h : (gAt cellSoon.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

/-- With the screen at pixel 2880 he is right of pixel 2878: no probe of his reads column 173, which shares its cells with 205. -/
def lastBands : List (UInt8 × UInt8 × UInt8) := [(0xB, 0x3F, 0xDF), (0xB, 0xE0, 0xFF), (0xC, 0, 0x52)]
theorem lastBands_ok : bandsOk lastBands 2880 3155 = true := by native_decide

def cellLastKit : cellLast.Kit 2880 3567 where
  lim := cellLast_limits
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := cellLast_move
  size := by native_decide
  push := cellLast_push
  scroll := by native_decide
  free := by native_decide
  need := Tail
  fits := last_need
  loads := cellLast_loads
  keeps := by native_decide
  watch := True
  stage _ p := tail_of (p trivial)
  room _ := by rw [cellLast_last]; decide
  lane := 3155
  lane_ok := by decide
  downs := [3]
  downs_ok _ h := by simpa using h
  aim := noJoint cellLast
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := sinkJoint cellLast cellLast_limits (by native_decide)
  sink_eff _ _ h := h
  sink_free _ := trivial
  alts := bandsOf lastBands
  spots _ low hi h s := in_bandsOf lastBands_ok low hi h s
  dry r m := by
    have h : (gAt cellLast.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

theorem cellWalk_low : (gAt cellWalk.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem cellSoon_low : (gAt cellSoon.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem cellLast_low : (gAt cellLast.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem cellSoon_size : cellSoon.ext.size = 1 := by native_decide
theorem cellLast_size : cellLast.ext.size = 1 := by native_decide

end Bed
end Smb.Level.Surface
