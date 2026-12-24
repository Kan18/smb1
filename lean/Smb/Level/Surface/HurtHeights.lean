import Smb.Level.Play.SizeVert
import Smb.Level.Surface.EdgeWay
import Smb.Level.Surface.BedPoise
import Smb.Level.Surface.SmartSizes

/-!
# His height behind his routine, whatever he is doing, anywhere on the screen

`Poised.ahead` is for normal control between the screen's edges. `Upright` is `Poised` without the edges, and `Upright.ahead` says the same for anyone alive: his routine is that of normal control
(`Stepped.freed`), and up and down it does as in the middle of the screen (`Strolls.mid`). `Upright.stays`: while his size changes, his height is as it was (`size_vert`).
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface.Soon Stride
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (source)

/-- **What is asked of his height between two frames**: `Poised` without `Inside`. -/
structure Upright (r : Ram) : Prop where
  airy : Falling.Airy r
  page : r 0xB5 ≤ 1
  grounded : r 0xB5 = 1 → Grounded r

theorem Poised.upright {r : Ram} (h : Poised r) : Upright r := ⟨h.airy, h.page, h.grounded⟩
theorem Steer.FitW.upright {r : Ram} (h : Steer.FitW r) : Upright r := ⟨h.airy, h.page, h.grounded⟩

variable {r c d q : Ram}

/-- On his way down he is at most 4 pixels in the floor: `soft_of` anywhere on the screen. -/
theorem strolls_soft (M : Strolls r) (a : AgreeM q (moveRam r)) (up : q 0xB5 = 1) (f : Falling.Airy r) (g : Grounded r) : Soft q := by
  have n : r 0x0E ≠ 0x0B := by rw [M.engine]; decide
  have v (i : UInt16) (hi : i ∈ vert) : moveRam (mid r) i = q i := ((mid_off r).vert n i hi).trans (a i (by revert i; decide)).symm
  have s : Soft (moveRam (mid r)) := soft_of M.mid (fun _ _ => rfl) ((v _ (by decide)).trans up) (mid_airy f) (mid_grounded (fun _ => g) ((mid_off r _ (by decide)).trans M.one))
  unfold Soft at s ⊢
  rwa [v 0xCE (by decide), v 0x9F (by decide)] at s

private theorem same_of (dl : Delayed2 r c) (a : UInt16) (ha : a ∈ ([0xCE, 0xB5, 0x416, 0x709, 0x70A, 0x9F, 0x433, 0x1D, 0x57, 0x0E, 0x70B, 0x74E] : List UInt16)) : c a = r a :=
  dl a (by revert a; decide) (by revert a; decide) (by revert a; decide)

/-- **Behind his routine he is above the screen, above the floor, or at most 4 pixels in it on his way down.** -/
theorem Upright.ahead (h : Upright r) (hale : Hale r) (n : r 0x0E ≠ 0x0B ∧ r 0x0E ≠ 7) (size : r 0x70B = 0) (land : r 0x74E ≠ 0) : Awaits Play.Stepped Bed.heights r := by
  intro c d w st
  have k := same_of w
  have dr : Drift r c := .of_same fun a ha => w a (by revert a; decide) (by revert a; decide) (by revert a; decide)
  have gc := dr.hale hale
  have S : Play.Steer c := ⟨(k _ (by decide)).trans size, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
  -- as in normal control
  have st' := st.freed S (by rw [k 0x0E (by decide)]; exact n)
  have g' := (freed_drift c).hale gc
  have ag := st'.agree (steady st'.dry ⟨(freed_same c (by decide)).trans S.size, g'.firm.edge, g'.firm.shown, g'.firm.speed, g'.firm.falls⟩)
  have k' (a : UInt16) (ha : a ∈ ([0xCE, 0xB5, 0x416, 0x709, 0x70A, 0x9F, 0x433, 0x1D, 0x57, 0x70B, 0x74E] : List UInt16)) : freed c a = r a :=
    (freed_same c (by revert a; decide)).trans (k a (by revert a; decide))
  have ea : airOf (freed c) = airOf r := airOf_congr fun i hi => k' i (by revert i; decide)
  have air : Falling.Airy (freed c) := h.airy.keeps (fun i hi => k' i (by revert i; decide)) (.inl (k' _ (by decide)))
  have pg : freed c 0xB5 ≤ 1 := by rw [k' _ (by decide)]; exact h.page
  have gr (o : freed c 0xB5 = 1) : Grounded (freed c) := by
    have g := h.grounded ((k' _ (by decide)).symm.trans o)
    exact ⟨by rw [k' 0x1D (by decide), ea]; exact g.air, by rw [k' 0x1D (by decide), ea]; exact g.floor⟩
  have mv (o : freed c 0xB5 = 1) : Strolls (freed c) :=
    ⟨st'.dry, freed_does c, o, by rw [k' 0x74E (by decide)]; exact land, g'.firm.falls, fun z => (air.row z).1, g'.firm.speed⟩
  have low (o : freed c 0xB5 = 1) : cat (freed c 0xCE) (freed c 0x416) < 0xB100 := by
    by_cases z : freed c 0x1D = 0
    · exact (gr o).floor z
    · exact UInt16.lt_trans ((gr o).air z) (by decide)
  have rng : 0x800000 ≤ tall (freed c) ∧ tall (freed c) < 0x81B100 := by
    by_cases o : freed c 0xB5 = 1
    · exact Bed.page_one o (low o)
    · exact ⟨(Bed.page_low pg o).1, UInt32.lt_trans (Bed.page_low pg o).2 (by decide)⟩
  have near : Near24 (tall (freed c)) (tall (freed d)) := by
    have := tall_move st'.dry (freed_does c) g'.firm.falls.state (vok_byte g'.firm.falls.speed) (UInt32.le_trans (by decide) rng.1) (UInt32.le_trans (UInt32.le_of_lt rng.2) (by decide))
    rwa [← tall_congr (r := moveRam (freed c)) (r' := freed d) fun i hi => ag i (by revert i; decide)] at this
  have back (a : UInt16) (ha : a ≠ 0x0E) : freed d a = d a := freed_same d ha
  rcases Bed.page_near rng.1 rng.2 near with e | e | e
  · exact ⟨_, List.mem_cons_self, fun x hx => by rw [List.mem_singleton.1 hx]; simp [VS.mem, ← back 0xB5 (by decide), e]⟩
  · exact ⟨_, List.mem_cons_self, fun x hx => by rw [List.mem_singleton.1 hx]; simp [VS.mem, ← back 0xB5 (by decide), e]⟩
  have so : d 0xCE < 0xB0 ∨ Soft d := by
    by_cases o : freed c 0xB5 = 1
    · right
      have s := strolls_soft (mv o) ag e air (gr o)
      unfold Soft at s ⊢
      rwa [back 0xCE (by decide), back 0x9F (by decide)] at s
    · left
      rw [← back 0xCE (by decide)]
      exact Bed.enters (Bed.page_low pg o).2 near e
  have e : d 0xB5 = 1 := (back _ (by decide)).symm.trans e
  by_cases l : d 0xCE < 0xB0
  · refine ⟨Bed.aboveC, by simp [Bed.heights], fun x hx => ?_⟩
    simp only [Bed.aboveC, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [VS.mem, e]
    · exact mem_bytes.2 (decide_eq_true l)
  · obtain ⟨s1, s2⟩ := so.resolve_left l
    have up : 0xB0 ≤ d 0xCE := UInt8.not_lt.1 l
    refine ⟨Bed.sunkC, by simp [Bed.heights], fun x hx => ?_⟩
    simp only [Bed.sunkC, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · simp [VS.mem, e]
    · have : d 0xCE = 0xB0 ∨ d 0xCE = 0xB1 ∨ d 0xCE = 0xB2 ∨ d 0xCE = 0xB3 ∨ d 0xCE = 0xB4 := by generalize d 0xCE = x at *; bv_decide
      simpa [VS.mem] using this
    · exact mem_bytes.2 (decide_eq_true (s2 up))

/-! ## While his size changes -/

/-- **He is above the screen, above the floor, or stands on it.** -/
theorem Upright.stays (h : Upright r) (hale : Hale r) : Awaits Sizing Rest.stands r := by
  intro c d w st
  have k := same_of w
  have dr : Drift r c := .of_same fun a ha => w a (by revert a; decide) (by revert a; decide) (by revert a; decide)
  have ag := st.agree (dr.hale hale).firm.falls.state
  have e5 : d 0xB5 = r 0xB5 := (ag _ (by decide)).trans ((size_vert c _ (by decide)).trans (k _ (by decide)))
  have eC : d 0xCE = r 0xCE := (ag _ (by decide)).trans ((size_vert c _ (by decide)).trans (k _ (by decide)))
  by_cases o : r 0xB5 = 1
  · by_cases l : r 0xCE < 0xB0
    · refine ⟨Bed.aboveC, by simp [Rest.stands], fun x hx => ?_⟩
      simp only [Bed.aboveC, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [VS.mem, e5, o]
      · exact mem_bytes.2 (by rw [eC]; exact decide_eq_true l)
    · have g := h.grounded o
      have low : cat (r 0xCE) (r 0x416) < 0xB100 := by
        by_cases z : r 0x1D = 0
        · exact g.floor z
        · exact UInt16.lt_trans (g.air z) (by decide)
      have : r 0xCE = 0xB0 := by
        have := (cat_lt (r 0xCE) (r 0x416)).2.2.1.mp low
        have l := UInt8.not_lt.1 l
        generalize r 0xCE = a at *; bv_decide
      refine ⟨Rest.firmC, by simp [Rest.stands], fun x hx => ?_⟩
      simp only [Rest.firmC, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [VS.mem, e5, o]
      · simp [VS.mem, eC, this]
  · have z : r 0xB5 = 0 := (Steer.byte_two h.page).resolve_right o
    exact ⟨Bed.skyC, by simp [Rest.stands], fun x hx => by rw [List.mem_singleton.1 hx]; simp [VS.mem, e5, z]⟩

#print axioms Upright.ahead
#print axioms Upright.stays
end Smb.Level.Surface
