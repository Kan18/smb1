import Smb.Bound.SweepFoot
import Smb.Level.Pipe.Place

/-!
# From the actual right-cap read to a minimum approach distance

Use the visible-screen invariant rather than carrying the entire loader
history through the probe. The only special writer obligation is that
a new $11 at $64A appears no sooner than the stated screen threshold.
All other writers, including deletions, preserve the implication
whenever the screen does not move backwards.
-/
namespace Smb.Level.Play.SweepPlace
open Smb.Goal Smb.Plan Smb.Sim Smb.Abs Smb.Sum Stride Smb.Bound.Sweep
open Smb.Bound.SpeedLink (HC hc pos16)

def Lit (r : Ram) : Prop := r 0x64A = 0x11 → 421 ≤ Scroll.screen r

def LightStep (r r' : Ram) : Prop :=
  Scroll.screen r ≤ Scroll.screen r' ∧
    (r 0x64A ≠ 0x11 → r' 0x64A = 0x11 → 421 ≤ Scroll.screen r')

theorem Lit.advance {r r' : Ram} (h : Lit r) (s : LightStep r r') : Lit r' := by
  intro a
  by_cases h0 : r 0x64A = 0x11
  · exact Nat.le_trans (h h0) s.1
  · exact s.2 h0 a

theorem LightStep.unchanged {r r' : Ram} (le : Scroll.screen r ≤ Scroll.screen r')
    (same : r' 0x64A = r 0x64A) : LightStep r r' :=
  ⟨le,fun h e => (h (same.symm.trans e)).elim⟩

theorem LightStep.loaded {r r' : Ram} (le : Scroll.screen r ≤ Scroll.screen r')
    (lead : Lead 384 r) (w : r 0x64A ≠ 0x11 → r' 0x64A = 0x11 → 805 ≤ ahead r) :
    LightStep r r' := by
  refine ⟨le,?_⟩
  intro old new
  have bound := w old new
  unfold Lead at lead
  omega

theorem loaderFloor {r : Ram} (lead : Lead 384 r) (progress : 51 ≤ column r + rest r) :
    432 ≤ Scroll.screen r := by
  unfold Lead ahead at lead
  omega

theorem no_contact {r : Ram} (s : Steer r) (lit : Lit r)
    (short : place r = 65535 ∨ place r < 916) : ¬ Foot.Contact r := by
  intro h
  have low := lit h.cap
  have c := h.column
  rw [Pixel.world,← pos16_eq] at c
  refine Pixel.window (pos16 (r 0x6D) (r 0x86)) (pos16 (r 0x71A) (r 0x71C)) ?_ ?_ ?_ c
  · have := s.shown
    simpa [shown, hc, HC.D, HC.P, HC.L, decide_eq_true_eq] using of_decide_eq_true this
  · rw [screen_L] at low
    exact UInt16.le_iff_toNat_le.2 (by simpa [hc,HC.L] using low)
  · unfold place at short
    rcases short with e | e
    · left; exact UInt16.toNat_inj.1 (by simpa [hc,HC.P] using e)
    · right; exact UInt16.lt_iff_toNat_lt.2 (by simpa [hc,HC.P] using e)

/-- Apply at the *same* instruction boundary as the $E3E8 right-foot
read. No hypothesis quantifies over arbitrary possible intermediate
states from an unrelated or reordered movement witness. -/
theorem later_than_363 {r : Ram} {i m : Nat} {rom : Foot.Memory} {k y : UInt8}
    (u : Way (40*256) 0 (0+i) m r) (s : Steer r) (lit : Lit r)
    (tbl : Foot.SizeTable rom) (idx : Foot.Base k) (reg : y = k+1)
    (onMap : r 0xCE < 0xD0) (loc : Foot.Only r 0x11 0x64A)
    (hit : Smb.Routine.bbTile rom r 0 (y+1) = 0x11) : 364 ≤ i := by
  apply Nat.le_of_not_lt
  intro hi
  exact no_contact s lit (opening_place u s hi) (Foot.call tbl idx reg onMap loc hit)

#print axioms no_contact
#print axioms later_than_363
end Smb.Level.Play.SweepPlace
