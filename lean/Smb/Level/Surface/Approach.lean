import Smb.Level.Surface.Through
import Smb.Level.Play.FromRest
import Smb.Level.Room.Climb

/-!
# From the exit pipe to the flagpole's lane

`approach`: small Mario comes out of the exit pipe at pixel 2616, at rest. For 231 frames he is short of pixel 3155, whatever happens, unless
he dies or goes into a pipe. Speed alone gives this (`from_rest` with the check of `Pace366`). Reaching the lane is not yet touching the pole.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Room Smb.Exec.Launch Stride
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.SpeedLink (HC hc)

/-- His place `n` frames into the run, for a start that counts as frame 1031. -/
def Approach (n : Nat) (x : X) (p : Nat) : Prop := 1031 ≤ n ∧ FromRest frames366 goal366 (2616 * 256) (n - 1031) x p

theorem approaching : Runner 3155 1262 Approach := from_rest launch366_ok (by decide) (by decide) (by decide)

def approachTame : Bool := (List.finRange 6).all fun k => (gAt Smb.Bound.Sweep.Rise.arrival.g (idOf k)).sub (tame k)

open Smb.Bound.Sweep in
theorem risen_rest : exactly Rise.arrival [(0x703, 0), (0x70B, 0)] = true := by native_decide

theorem risen_tame : approachTame = true := by native_decide

theorem _root_.Smb.Level.Room.Risen.surface {c : Plan.Core} (h : Risen c) (small : c.p.ram 0x756 = 0) {k : Nat}
    (time : 9624 ≤ left c.p.ram + k) : Stage Approach 1031 c ∧ ¬ Down c.p.ram ∧ Clocked (c.p.ram 0x762) k c.p.ram := by
  have e8 : c.p.ram 0x0E = 8 := h.cells (by decide)
  have edge_ : edge (hc c.p.ram) = true := by
    simp only [edge, HC.L, HC.R, hc, h.cells (a := 0x71A) (v := 0x0A) (by decide), h.cells (a := 0x71C) (v := 0) (by decide),
      h.cells (a := 0x71B) (v := 0x0A) (by decide), h.cells (a := 0x71D) (v := 0xFF) (by decide), h.cells (a := 0x3A1) (v := 0) (by decide)]
    decide
  have shown_ : shown (hc c.p.ram) = true := by
    simp only [shown, HC.D, HC.L, HC.P, hc, h.cells (a := 0x71A) (v := 0x0A) (by decide), h.cells (a := 0x71C) (v := 0) (by decide),
      h.cells (a := 0x6D) (v := 0x0A) (by decide), h.cells (a := 0x86) (v := 0x38) (by decide)]
    decide
  have pc : pace c.p.ram = 2616 * 256 := by
    simp only [pace, q32, HC.D, HC.L, HC.P, hc, h.cells (a := 0x71A) (v := 0x0A) (by decide), h.cells (a := 0x71C) (v := 0) (by decide),
      h.cells (a := 0x6D) (v := 0x0A) (by decide), h.cells (a := 0x86) (v := 0x38) (by decide), h.cells (a := 0x400) (v := 0) (by decide)]
    decide
  have v0 : c.p.ram 0x57 = 0 := h.cells (by decide)
  have r := h.fits.exactly risen_rest
  have r1 : c.p.ram 0x703 = 0 := r.atByte _ _ (by decide)
  have r2 : c.p.ram 0x70B = 0 := r.atByte _ _ (by decide)
  refine ⟨.first ⟨h.entry, h.aligned, ?_, by omega, by rw [h.screen]; decide⟩ h.behind h.lead, ?_, ?_⟩
  · refine .inr (.inr ⟨⟨⟨edge_, shown_, by rw [v0]; decide, ?_⟩, ?_⟩,
      .inr (.inr ⟨e8, fun v hv => ⟨Nat.le_refl _, .start launch366_ok ?_ (Nat.le_of_eq pc)⟩, h.cells (by decide), r2, small⟩)⟩)
    · refine ⟨?_, ?_⟩
      · rw [h.cells (a := 0x9F) (v := 0) (by decide), h.cells (a := 0x433) (v := 0) (by decide), h.cells (a := 0x70A) (v := 0x28) (by decide)]; decide
      · rw [h.cells (a := 0x1D) (v := 0) (by decide)]; decide
    · unfold stale; rw [h.cells (a := 0x6FF) (v := 0) (by decide)]; decide
    · obtain rfl : v = 0 := by rcases hv with rfl | rfl; exact v0; rfl
      simp only [readX, h.cells (a := 0x700) (v := 0) (by decide), h.cells (a := 0x705) (v := 0) (by decide), h.cells (a := 0x33) (v := 1) (by decide),
        h.cells (a := 0x45) (v := 0) (by decide), r1]
  · rintro (d | d) <;> rw [e8] at d <;> cases d
  · obtain ⟨t, _, _⟩ := h.timer
    exact ⟨⟨t, h.cells (by decide), time⟩, h.cells (by decide), rfl, t, h.cells (by decide),
      .inl fun k => VS.sub_sound (List.all_eq_true.1 risen_tame k (List.mem_finRange k)) (h.fits.glob _)⟩

/-- **From the exit pipe**, `k₀` frames of the game timer since it showed 400: 231 frames later he is still short of the lane. -/
theorem approach (K1 : walk.Checks walkKit) (K2 : near.Checks nearKit) (o : UInt8) (T start k₀ : Nat) (hk₀ : k₀ ≤ 7000) :
    Leg oneOne T (fun q c => start ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x762 = o ∧ 9624 ≤ left c.p.ram + k₀) fun q c => ∃ k, start + k ≤ q ∧ k ≤ 231 ∧
      Clocked o (k₀ + k) c.p.ram ∧ (k = 231 ∧ Stage Approach 1262 c ∧ ¬ Down c.p.ram ∨ Fell (1031 + k) c ∨ Piped (1031 + k) c) := by
  refine (through_from K1 K2 o T start 1031 k₀ approaching (by decide) (by decide) hk₀).mono (fun q c ⟨hq, h, s, e, t⟩ => ?_) fun q c _ ⟨k, hq, hk, p, x⟩ => ?_
  · have := h.surface s t
    exact ⟨hq, this.1, this.2.1, e ▸ this.2.2⟩
  · exact ⟨k, hq, by omega, p, x.imp (fun ⟨e, r⟩ => ⟨by omega, r⟩) id⟩

#print axioms approach
end Smb.Level.Surface
