import Smb.Level.Pipe.Blank
import Smb.Level.Play.Checks

/-!
# What `blank` supplies to the frames in which Mario is interrupted
-/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.Sweep (Pixel.right Pixel.band Pixel.resident)

/-- The loader has not got to the pipe's column. -/
def Short (r : Ram) : Prop := column r ≤ 50

theorem Short.of_behind {fin : UInt8} {r : Ram} (h : Behind fin 815 r) : Short r := by
  have := h.2
  unfold ahead at this
  unfold Short
  omega

theorem Short.fits (r : Ram) (h : Short r) : ∃ cs, blank.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true := by
  have ok := List.all_eq_true.1 blank_loads
  unfold Short column at h
  have b {n : Nat} {v : UInt8} (e : v.toNat = n) : v = n.toUInt8 := by rw [← e]; exact UInt8.ofNat_toNat.symm
  by_cases p : (r 0x725).toNat ≤ 2
  · refine ⟨_, ok _ List.mem_cons_self, fun d hd => ?_⟩
    simp only [List.drop, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    show VS.mem _ (r 0x725) = true
    rcases (by omega : (r 0x725).toNat = 0 ∨ (r 0x725).toNat = 1 ∨ (r 0x725).toNat = 2) with e | e | e <;> rw [b e] <;> rfl
  · refine ⟨_, ok _ (List.mem_cons_of_mem _ List.mem_cons_self), fun d hd => ?_⟩
    simp only [List.drop, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · show VS.mem _ (r 0x725) = true
      rw [b (show (r 0x725).toNat = 3 by omega)]; rfl
    · show VS.mem _ (r 0x726) = true
      rcases (by omega : (r 0x726).toNat = 0 ∨ (r 0x726).toNat = 1 ∨ (r 0x726).toNat = 2) with e | e | e <;> rw [b e] <;> rfl

theorem blank_place : (List.range 0x1A0).all (fun i => !(gAt blank.G (0x500 + i.toUInt16)).mem 0x11) = true := by native_decide

theorem blank_tiles {y : Ram} (m : blank.Mem y) (on : y 0xCE < 0xD0) : y (Probe.spot y) ≠ 0x11 := by
  intro e
  obtain ⟨lo, up⟩ := Pixel.resident (y 0x6D) (y 0x86) 12 (y 0xCE) on
  change 0x500 ≤ Probe.spot y at lo
  change Probe.spot y ≤ 0x69F at up
  generalize Probe.spot y = i at lo up e
  have lt : i - 0x500 < 0x1A0 := by bv_decide
  have k := List.all_eq_true.1 blank_place _ (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 lt))
  rw [show (i - 0x500).toNat.toUInt16 = i - 0x500 from UInt16.ofNat_toNat, show 0x500 + (i - 0x500) = i by bv_decide] at k
  have g := m.glob i
  rw [e] at g
  simp [g] at k

theorem set_ne {v : VS} {n : Nat} (h : v.sub (.set ((List.range n).map Nat.toUInt8)) = true) (hn : n ≤ 256) {u : UInt8} (m : v.mem u = true) : u.toNat < n :=
  (small_mem hn).1 (VS.sub_sound h m)

theorem blank_foot : blank.free Probe.used = true := by native_decide

def blankKit : blank.Kit 0 815 where
  lim := blank_limits
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := by native_decide
  size := by native_decide
  push := blank_push
  scroll := by native_decide
  free := blank_foot
  need := Short
  fits := Short.fits
  loads := Area.loads blank_loader
  keeps := by native_decide
  watch := True
  stage _ h := Short.of_behind (h trivial)
  room _ := by rw [blank_last]; decide
  lane := 916
  lane_ok := by decide
  downs := []
  downs_ok _ h := by cases h
  aim := footJoint blank blank_limits blank_foot
  aim_eff _ _ h := h
  sink := noJoint blank
  sink_eff _ _ h := h.elim
  sink_free _ := trivial
  alts := [[]]
  aimed _ _ _ _ _ m on := blank_tiles m on
  spots _ _ _ _ _ := ⟨[], List.mem_singleton.2 rfl, fun _ h => by cases h⟩
  dry r m := by
    have h : (gAt blank.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ (set_ne (n := 10) (by native_decide) (by decide) (m.glob 0x70D))

end Smb.Level.Pipe
