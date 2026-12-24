import Smb.Level.Surface.UnstruckRun
import Smb.Level.Surface.SmartSizes

/-!
# Where a hurt Mario is behind his routine, right of the last block

`far_step`, `far_stay`: as `way_on`, for the frames in which he is hurt: his routine runs, or his size changes. Behind it he is at pixel 2744 to 3135 while the screen is at 2879 at most.
-/
namespace Smb.Level.Surface.Unstruck
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Bed Stride Open
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Bound.SpeedPlay (scC)

variable {r : Ram}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- The scroll handler alone does not take him back by more than 4.5 pixels. -/
theorem back_s (a : HC) (lock lr : UInt8) (e : edge a = true) (world : a.L < 0xFF00) (low : 16 ≤ a.L) (i : shown a = true) : at32 a ≤ at32 (scC a lock lr) + 1152 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, HC.L, HC.R, HC.P, HC.D, pos16] at *
  simp only [scC, at32, HC.P, HC.L, HC.R, pos16]
  bv_decide

theorem stays_back {c d : Ram} (g : Hale c) (st : Sizing c d) (world : (hc c).L < 0xFF00) (low : 16 ≤ (hc c).L.toNat) : placeR c ≤ placeR d + 1152 := by
  obtain ⟨lock, lr, hm⟩ := hc_size c
  have k := back_s (hc c) lock lr g.firm.edge world (UInt16.le_iff_toNat_le.2 low) g.firm.shown
  rw [← hm, ← agree_hc (st.agree g.firm.falls.state)] at k
  have a1 := at32_place c
  have a2 := at32_place d
  have k := UInt32.le_iff_toNat_le.1 k
  rw [UInt32.toNat_add] at k
  simp only [show (1152 : UInt32).toNat = 1152 from rfl] at k
  omega

/-- What both have in common: from the numbers behind the routine to the band. -/
theorem far_in {x y : Ram} (dr : Drift r x) (sx : Scroll.screen x = Scroll.screen r) (hx : Hale x) (lo : from_ ≤ pace r) (near : 16 ≤ Scroll.screen r) (hi : Scroll.screen r ≤ 2879)
    (g : Hale y) (T : Scroll.screen y ≤ Scroll.screen x + 3) (up : Scroll.screen x ≤ Scroll.screen y) (b : placeR x ≤ placeR y + 1152) : ∃ l ∈ bandsOf wayPlaces, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  have world : (hc x).L < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by rw [← screen_left]; show _ < 65280; omega)
  have low : 16 ≤ (hc x).L.toNat := by rw [← screen_left]; omega
  have pp := (Wide.pace_place hx.firm.shown (UInt16.lt_trans world (by decide)) low).2
  rw [dr.pace] at pp
  have e := place_split y
  have sub := (y 0x400).toNat_lt
  have a := (shown_right g.firm.shown (by omega) (by omega)).2
  exact in_way (by unfold from_ at lo; omega) (by unfold placeR; omega)

theorem ready_screen {x : Ram} (h : Play.Ready r x) : Scroll.screen x = Scroll.screen r := screen_congr fun a ha => h.load a (by revert a; decide)

theorem far_step (hale : Hale r) (size : r 0x70B = 0) (does : r 0x0E ≠ 0x0B) (lo : from_ ≤ pace r) (near : 16 ≤ Scroll.screen r) (hi : Scroll.screen r ≤ 2879) :
    ∀ x y, Play.Ready r x → Play.Stepped x y → ∃ l ∈ bandsOf wayPlaces, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  intro x y rd st
  have hx := rd.drift.hale hale
  have sc := ready_screen rd
  have size' : x 0x70B = 0 := (rd.keep _ (by decide)).trans size
  have world : (hc x).L < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by rw [← screen_left]; show _ < 65280; omega)
  have low : 16 ≤ (hc x).L.toNat := by rw [← screen_left]; omega
  obtain ⟨g, _, T⟩ := moved_numbers (A := openLast) (w := False) (b := 0) (s := 0) (l := Scroll.screen x) hx size' (by rw [rd.keep _ (by decide)]; exact does)
    ⟨False.elim, False.elim, Nat.zero_le _, Nat.le_refl _⟩ (by omega) st (moving_near (ex := []) (.refl _ y)) (.inl rfl)
  have S : Play.Steer x := ⟨size', hx.firm.edge, hx.firm.shown, hx.firm.speed, hx.firm.falls⟩
  exact far_in rd.drift sc hx lo near hi g T.high (screen_stepped' S st (by omega)).1 (goes_back st S world low)

theorem far_stay (hale : Hale r) (lo : from_ ≤ pace r) (near : 16 ≤ Scroll.screen r) (hi : Scroll.screen r ≤ 2879) :
    ∀ x y, Play.Ready r x → Sizing x y → ∃ l ∈ bandsOf wayPlaces, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  intro x y rd st
  have hx := rd.drift.hale hale
  have sc := ready_screen rd
  have world : (hc x).L < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by rw [← screen_left]; show _ < 65280; omega)
  have low : 16 ≤ (hc x).L.toNat := by rw [← screen_left]; omega
  obtain ⟨g, _, T⟩ := sized_numbers (A := openLast) (w := False) (b := 0) (s := Scroll.screen x) (l := Scroll.screen x) hx
    ⟨False.elim, False.elim, Nat.le_refl _, Nat.le_refl _⟩ (by omega) st (moving_near (ex := []) (.refl _ y)) (.inl rfl)
  exact far_in rd.drift sc hx lo near hi g T.high T.low (stays_back hx st world low)

/-- At the start of the world he is in its first two pages. -/
theorem early_c (a : HC) (i : shown a = true) (l : a.L < 16) : q32 a < 131072 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [shown, HC.L, HC.P, HC.D, pos16] at *
  simp only [q32, HC.P, HC.L, HC.D, pos16]
  bv_decide
/-- So the screen is not there. -/
theorem screen_near (hale : Hale r) (lo : from_ ≤ pace r) : 16 ≤ Scroll.screen r := by
  refine Nat.le_of_not_lt fun h => ?_
  have k := UInt32.lt_iff_toNat_lt.1 (early_c (hc r) hale.firm.shown (UInt16.lt_iff_toNat_lt.2 (by rw [← screen_left]; exact h)))
  simp only [show (131072 : UInt32).toNat = 131072 from rfl] at k
  unfold from_ pace at lo; omega

#print axioms far_step
#print axioms far_stay
end Smb.Level.Surface.Unstruck
