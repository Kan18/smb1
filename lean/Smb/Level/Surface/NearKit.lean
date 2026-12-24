import Smb.Level.Surface.Near

/-!
# What `near` supplies to a frame

With the screen 2683 pixels in and Mario short of pixel 3155, his place is in one of four bands. The bounds between them are where the
block buffer's column wraps (`$E0`) and where the page changes.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.SpeedLink (HC hc)

theorem place_split (y : Ram) : place y = 256 * (y 0x6D).toNat + (y 0x86).toNat := by
  have e (a b : UInt8) : Smb.Bound.SpeedLink.pos16 a b = a.toUInt16 * 256 + b.toUInt16 := by simp only [Smb.Bound.SpeedLink.pos16]; bv_decide
  have := (y 0x6D).toNat_lt; have := (y 0x86).toNat_lt
  simp only [place, hc, HC.P, e, UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, UInt16.toNat_ofNat]
  omega

/-- On the screen: at most a pixel left of its edge. -/
theorem shown_right {y : Ram} (s : shown (hc y) = true) (h0 : 0 < Scroll.screen y) (hi : Scroll.screen y < 0xFF00) :
    Scroll.screen y ≤ place y + 1 ∧ place y ≤ Scroll.screen y + 240 := by
  have key : ∀ P L : UInt16, P - L + 1 ≤ 0xF1 → 0 < L → L < 0xFF00 → L ≤ P + 1 ∧ P ≤ L + 240 ∧ P < 0xFFFF ∧ L + 240 ≥ L := by intro P L; bv_decide
  rw [screen_left] at h0 hi ⊢
  have h0' : 0 < (hc y).L := UInt16.lt_iff_toNat_lt.2 h0
  have hi' : (hc y).L < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by simpa using hi)
  obtain ⟨a, b, c, _⟩ := key (hc y).P _ (of_decide_eq_true s) h0' hi'
  have a := UInt16.le_iff_toNat_le.1 a
  have b := UInt16.le_iff_toNat_le.1 b
  have c := UInt16.lt_iff_toNat_lt.1 c
  simp only [UInt16.toNat_add, UInt16.toNat_ofNat] at a b c
  unfold place
  simp at a b c hi
  omega

/-- The bands of his place: pages `$A`, `$B` and `$C`. -/
def bands : List Cells :=
  [[(0x6D, .set [0xA]), (0x86, bytes (Play.within 0x78 0xFF))], [(0x6D, .set [0xB]), (0x86, bytes (Play.within 0 0xDF))],
    [(0x6D, .set [0xB]), (0x86, bytes (Play.within 0xE0 0xFF))], [(0x6D, .set [0xC]), (0x86, bytes (Play.within 0 0x52))]]

theorem in_bands {y : Ram} (low : 2683 ≤ Scroll.screen y) (hi : Scroll.screen y < 0xFF00) (h : place y = 65535 ∨ place y < 3155)
    (s : shown (hc y) = true) : ∃ l ∈ bands, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  have a := place_split y
  have b := shown_right s (by omega) hi
  have h : place y < 3155 := by omega
  have hx := (y 0x86).toNat_lt
  have k {n : Nat} {v : UInt8} (e : v.toNat = n) : v = n.toUInt8 := by rw [← e]; exact UInt8.ofNat_toNat.symm
  have m {u : UInt8} {p q : UInt8} (h1 : p.toNat ≤ u.toNat) (h2 : u.toNat ≤ q.toNat) : (bytes (Play.within p q)).mem u = true :=
    mem_bytes.2 (within_iff.2 ⟨h1, h2⟩)
  have fin {l : Cells} (hl : l ∈ bands) {p : UInt8} {v : VS} (e : l = [(0x6D, .set [p]), (0x86, v)]) (hp : y 0x6D = p) (hv : v.mem (y 0x86) = true) :
      ∃ l ∈ bands, ∀ d ∈ l, d.2.mem (y d.1) = true := by
    refine ⟨l, hl, fun d hd => ?_⟩
    subst e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, hp]
    · exact hv
  rcases (by omega : (y 0x6D).toNat = 0xA ∨ (y 0x6D).toNat = 0xB ∨ (y 0x6D).toNat = 0xC) with e | e | e
  · exact fin (l := _) List.mem_cons_self rfl (k e) (m (show 0x78 ≤ _ by omega) (show _ ≤ 0xFF by omega))
  · by_cases w : (y 0x86).toNat ≤ 0xDF
    · exact fin (l := _) (List.mem_cons_of_mem _ List.mem_cons_self) rfl (k e) (m (Nat.zero_le _) w)
    · exact fin (l := _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl (k e) (m (show 0xE0 ≤ _ by omega) (show _ ≤ 0xFF by omega))
  · exact fin (l := _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) rfl (k e)
      (m (Nat.zero_le _) (show _ ≤ 0x52 by omega))

/-- The bands apart behind his routine, for the solver. -/
def nearHints : String := headHints ++ "
track 86
track 6d
splitcr 6d b15a e500
splitcb 86 b15a e500 40 e0
"

def nearKit : near.Kit 2683 0 where
  lim := near_limits
  tock := by native_decide
  anim := by native_decide
  hitO := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  hm := frameHints
  hz := frameHints
  move := by native_decide
  size := by native_decide
  push := near_push
  scroll := by native_decide
  free := by native_decide
  need := fun _ => True
  fits := fun r _ => ⟨_, near_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩
  loads := Area.loads near_loader
  keeps := by native_decide
  watch := False
  stage _ _ := trivial
  room h := h.elim
  lane := 3155
  lane_ok := by decide
  downs := [3]
  downs_ok _ h := by simpa using h
  aim := noJoint near
  aim_eff _ _ h := h.elim
  aimed _ _ _ _ _ := trivial
  sink := sinkJoint near near_limits (by native_decide)
  sink_eff _ _ h := h
  sink_free _ := trivial
  alts := bands
  spots _ low hi h s := in_bands low hi h s
  dry r m := by
    have h : (gAt near.G 0x74E).sub (.set [1]) = true := by native_decide
    have : r 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound h (m.glob 0x74E)
    rw [this]; decide
  ten r m := Nat.le_of_lt_succ ((small_mem (n := 10) (by decide)).1 (VS.sub_sound (by native_decide) (m.glob 0x70D)))

end Smb.Level.Surface
