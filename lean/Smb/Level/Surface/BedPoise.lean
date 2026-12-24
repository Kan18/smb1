import Smb.Level.Surface.BedFrame
import Smb.Level.Surface.BedHeights
import Smb.Level.Surface.PoleOpen

/-!
# His height behind his routine, from what holds between two frames

`Poised r`: `$B5` is 0 or 1, and on the screen he is `Grounded` and not at the edges. `Poised.ahead`: then `Promised heights r`, which a frame in `bedWalk` and `bedNear` asks for.
Nothing is asked of `$B5` behind his routine.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface.Soon
open Smb.Bound.SpeedLink (HC hc)

/-- **What is asked of him between two frames.** -/
structure Poised (r : Ram) : Prop where
  airy : Falling.Airy r
  /-- He is not below the screen, and at most 256 pixels above it. -/
  page : r 0xB5 ≤ 1
  grounded : r 0xB5 = 1 → Grounded r
  inside : r 0xB5 = 1 → Inside r

variable {r c d : Ram}

theorem Bed.page_near {h c m : UInt8} {a : UInt32} (lo : 0x800000 ≤ a) (hi : a < 0x81B100) (n : Near24 a (high24 h c m)) : h = 0 ∨ h = 0xFF ∨ h = 1 := by
  unfold Near24 high24 at n; bv_decide
theorem Bed.page_low {h c m : UInt8} (k : h ≤ 1) (n : h ≠ 1) : 0x800000 ≤ high24 h c m ∧ high24 h c m < 0x810000 := by unfold high24; constructor <;> bv_decide
theorem Bed.page_one {h c m : UInt8} (k : h = 1) (p : cat c m < 0xB100) : 0x800000 ≤ high24 h c m ∧ high24 h c m < 0x81B100 := by
  unfold high24; unfold cat at p; constructor <;> bv_decide
theorem Bed.enters {h c m : UInt8} {a : UInt32} (hi : a < 0x810000) (n : Near24 a (high24 h c m)) (k : h = 1) : c < 0xB0 := by
  unfold Near24 high24 at n; bv_decide

/-- **Behind his routine he is above the screen, above the floor, or at most 4 pixels in it on his way down.** -/
theorem Poised.ahead (h : Poised r) (hale : Hale r) (e8 : r 0x0E = 8) (size : r 0x70B = 0) (land : r 0x74E ≠ 0) (world : (hc r).L < 0xFF00) : Promised Bed.heights r := by
  intro c d w st
  have k (a : UInt16) (ha : a ∈ [0xCE, 0xB5, 0x416, 0x709, 0x70A, 0x9F, 0x433, 0x1D, 0x57, 0x0E, 0x70B, 0x74E, 0x6D, 0x86, 0x400, 0x71A, 0x71B, 0x71C, 0x71D, 0x3A1]) : c a = r a :=
    w a (by revert a; decide) (by revert a; decide)
  have dr : Drift r c := .of_same fun a ha => w a (by revert a; decide) (by revert a; decide)
  have gc := dr.hale hale
  have eL : (hc c).L = (hc r).L := by simp only [HC.L, hc, k 0x71A (by decide), k 0x71C (by decide)]
  have eD : (hc c).D = (hc r).D := by simp only [HC.D, HC.L, HC.P, hc, k 0x71A (by decide), k 0x71C (by decide), k 0x6D (by decide), k 0x86 (by decide)]
  have ea : airOf c = airOf r := airOf_congr fun i hi => k i (by revert i; decide)
  have falls := gc.firm.falls
  have S : Steer c := ⟨(k _ (by decide)).trans size, gc.firm.edge, gc.firm.shown, gc.firm.speed, falls⟩
  have ag := st.agree (steady st.dry S)
  have air : Falling.Airy c := h.airy.keeps (fun i hi => k i (by revert i; decide)) (.inl (k _ (by decide)))
  have e5 : c 0xB5 = r 0xB5 := k _ (by decide)
  have pg : c 0xB5 ≤ 1 := by rw [e5]; exact h.page
  have gr (o : c 0xB5 = 1) : Grounded c := by
    have g := h.grounded (e5 ▸ o)
    exact ⟨by rw [k 0x1D (by decide), ea]; exact g.air, by rw [k 0x1D (by decide), ea]; exact g.floor⟩
  have mv (o : c 0xB5 = 1) : Moves c :=
    ⟨st.dry, (k _ (by decide)).trans e8, o, by rw [k 0x74E (by decide)]; exact land, falls, fun z => (air.row z).1, S.speed, S.edge, by rw [eL]; exact world, by
      unfold Inside; rw [eD]; exact h.inside (e5 ▸ o)⟩
  have low (o : c 0xB5 = 1) : cat (c 0xCE) (c 0x416) < 0xB100 := by
    by_cases z : c 0x1D = 0
    · exact (gr o).floor z
    · exact UInt16.lt_trans ((gr o).air z) (by decide)
  have rng : 0x800000 ≤ tall c ∧ tall c < 0x81B100 := by
    by_cases o : c 0xB5 = 1
    · exact Bed.page_one o (low o)
    · exact ⟨(Bed.page_low pg o).1, UInt32.lt_trans (Bed.page_low pg o).2 (by decide)⟩
  have near : Near24 (tall c) (tall d) := by
    have := tall_move st.dry ((k _ (by decide)).trans e8) falls.state (vok_byte falls.speed) (UInt32.le_trans (by decide) rng.1) (UInt32.le_trans (UInt32.le_of_lt rng.2) (by decide))
    rwa [← tall_congr (r := moveRam c) (r' := d) fun i hi => ag i (by revert i; decide)] at this
  rcases Bed.page_near rng.1 rng.2 near with e | e | e
  · exact ⟨_, List.mem_cons_self, fun x hx => by rw [List.mem_singleton.1 hx]; simp [VS.mem, e]⟩
  · exact ⟨_, List.mem_cons_self, fun x hx => by rw [List.mem_singleton.1 hx]; simp [VS.mem, e]⟩
  have so : d 0xCE < 0xB0 ∨ Soft d := by
    by_cases o : c 0xB5 = 1
    · exact .inr (soft_of (mv o) ag e air (gr o))
    · exact .inl (Bed.enters (Bed.page_low pg o).2 near e)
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

#print axioms Poised.ahead
end Smb.Level.Surface
