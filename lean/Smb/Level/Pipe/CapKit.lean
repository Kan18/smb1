import Smb.Level.Pipe.Cap
import Smb.Level.Play.Checks
import Smb.Bound.SweepPlace

/-!
# What `cap` supplies to the frames in which Mario is interrupted

With the screen 429 pixels in and Mario short of pixel 916, his right foot is not on `$64A`, the one cell of the block
buffer that can hold the pipe's top (`cap_tiles`).
-/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Sweep (Pixel.right Pixel.band Pixel.resident)

theorem cap_place : (List.range 0x1A0).all (fun i => i == 0x14A || !(gAt cap.G (0x500 + i.toUInt16)).mem 0x11) = true := by native_decide

/-- In the second stage's block buffer, `$11` is in `$64A` only. -/
theorem cap_only {r : Ram} (m : cap.Mem r) : Smb.Bound.Sweep.Foot.Only r 0x11 0x64A := by
  intro i lo hi e
  have lt : i - 0x500 < 0x1A0 := by bv_decide
  have k := List.all_eq_true.1 cap_place _ (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 lt))
  rw [show (i - 0x500).toNat.toUInt16 = i - 0x500 from UInt16.ofNat_toNat, show 0x500 + (i - 0x500) = i by bv_decide] at k
  have g := m.glob i
  rw [e] at g
  simp only [g, Bool.not_true, Bool.or_false, beq_iff_eq] at k
  have k : i - 0x500 = 0x14A := UInt16.toNat_inj.1 k
  bv_decide

/-- `SweepPlace.no_contact` from what it uses of him. -/
theorem no_contact {r : Ram} (s : shown (hc r) = true) (low : 421 ≤ Scroll.screen r) (short : place r = 65535 ∨ place r < 916) :
    ¬ Smb.Bound.Sweep.Foot.Contact r := by
  intro h
  have c := h.column
  rw [Smb.Bound.Sweep.Pixel.world, ← pos16_eq] at c
  refine Smb.Bound.Sweep.Pixel.window (Smb.Bound.SpeedLink.pos16 (r 0x6D) (r 0x86)) (Smb.Bound.SpeedLink.pos16 (r 0x71A) (r 0x71C)) ?_ ?_ ?_ c
  · simpa [shown, hc, HC.D, HC.P, HC.L, decide_eq_true_eq] using of_decide_eq_true s
  · rw [screen_L] at low
    exact UInt16.le_iff_toNat_le.2 (by simpa [hc, HC.L] using low)
  · unfold place at short
    rcases short with e | e
    · left; exact UInt16.toNat_inj.1 (by simpa [hc, HC.P] using e)
    · right; exact UInt16.lt_iff_toNat_lt.2 (by simpa [hc, HC.P] using e)

theorem cap_tiles {y : Ram} (m : cap.Mem y) (on : y 0xCE < 0xD0) (hL : 429 ≤ Scroll.screen y) (h : place y = 65535 ∨ place y < 916)
    (s : shown (hc y) = true) : y (Probe.spot y) ≠ 0x11 := by
  intro e
  obtain ⟨lo, up⟩ := Pixel.resident (y 0x6D) (y 0x86) 12 (y 0xCE) on
  have at_ : Probe.spot y = 0x64A := cap_only m _ lo up e
  rw [at_] at e
  exact no_contact s (by omega) h ⟨e, Pixel.right _ _ _ _ at_, Pixel.band _ _ _ at_⟩

def capKit : cap.Kit 429 1600 where
  lim := cap_limits
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := by native_decide
  size := by native_decide
  push := cap_push
  scroll := by native_decide
  free := cap_foot
  need := fun r => r 0x725 ≤ 11
  fits := fun _ h => ⟨_, cap_loads, pageCells_mem h⟩
  loads := Area.loads cap_loader
  keeps := by native_decide
  watch := True
  stage _ p := UInt8.le_iff_toNat_le.2 ((p trivial).page (n := 11) (by decide))
  room _ := by rw [cap_last]; decide
  lane := 916
  lane_ok := by decide
  downs := []
  downs_ok _ h := by cases h
  aim := footJoint cap cap_limits cap_foot
  aim_eff _ _ h := h
  sink := noJoint cap
  sink_eff _ _ h := h.elim
  sink_free _ := trivial
  alts := [[]]
  aimed _ hL _ h s m on := cap_tiles m on hL h s
  spots _ _ _ _ _ := ⟨[], List.mem_singleton.2 rfl, fun _ h => by cases h⟩
  dry r m := by
    have h : (gAt cap.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

end Smb.Level.Pipe
