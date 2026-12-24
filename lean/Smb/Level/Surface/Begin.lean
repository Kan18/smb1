import Smb.Level.Surface.Starts
import Smb.Level.Surface.Sprint
import Smb.Level.Surface.Half
import Smb.Bound.SweepOtherLeg

/-!
# The starts of play that the loads of 1-1 give, as starts of the surface leg

`PageStart.surface`: control at the start of the level, for either halfway page of the player who is not on. `HalfRestart.surface`:
control at the halfway page.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.Sweep (Restart PageStart HalfRestart withOther startLayout Has)
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.SpeedLink (HC hc)

/-! ## `$762` does not matter to a stage -/

def otherFree (A : Area) : Bool :=
  (gAt A.G 0x762).mem 0 && (gAt A.G 0x762).mem 5 && (List.range A.rels.size).all fun n => !(A.rels[n]!).cells.contains 0x762
theorem walk_other : otherFree walk = true := by native_decide
theorem near_other : otherFree near = true := by native_decide

theorem mem_other {A : Area} (h : otherFree A = true) {r r' : Ram} (m : A.Mem r) (e : ∀ a, a ≠ 0x762 → r' a = r a) (v : r' 0x762 = 0 ∨ r' 0x762 = 5) : A.Mem r' := by
  simp only [otherFree, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨b1, b2, b3, b4⟩ := m.base
  refine ⟨⟨(e _ (by decide)).trans b1, (e _ (by decide)).trans b2, (e _ (by decide)).trans b3, (e _ (by decide)).trans b4⟩, fun a => ?_, fun n hn => ?_⟩
  · by_cases ha : a = 0x762
    · rw [ha]
      rcases v with v | v <;> rw [v]
      · exact h.1.1
      · exact h.1.2
    · rw [e a ha]; exact m.glob a
  · exact relOk_congr (fun a ha => e a fun h' => h.2 n hn (h' ▸ ha)) (m.rel n hn)

section
variable {c : Plan.Core} (v : c.p.ram 0x762 = 0 ∨ c.p.ram 0x762 = 5)
include v

theorem Going.other {A : Area} (hA : otherFree A = true) {F : Nat → X → Nat → Prop} {s0 n : Nat} (g : Going A F s0 n (withOther 0 c)) : Going A F s0 n c := by
  have e : ∀ a, a ≠ 0x762 → c.p.ram a = (withOther 0 c).p.ram a := fun a ha => by simp [withOther, ha]
  have es : ∀ a ∈ loading.held, c.p.ram a = (withOther 0 c).p.ram a := fun a ha => e a (by revert a; decide)
  have dr : Drift (withOther 0 c).p.ram c.p.ram := .of_same fun a ha => e a (by revert a; decide)
  have sc := screen_congr es
  have g6 := g.entry
  refine ⟨⟨g6.pc, g6.sp, g6.bad, g6.i, g6.code, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, mem_other hA g6.ram.mem e v, ?_, ?_⟩, ?_, ?_, by rw [sc]; exact g.low, by rw [sc]; exact g.high⟩
  · rw [e _ (by decide)]; exact g6.frame.saved.1
  · rw [e _ (by decide)]; exact g6.frame.saved.2.1
  · rw [e _ (by decide)]; exact g6.frame.saved.2.2
  · rw [e _ (by decide)]; exact g6.frame.ctrl
  · rw [e _ (by decide)]; exact g6.flags
  · rw [e 0x340 (by decide), e 0x773 (by decide)]; exact g6.ram.two
  · rw [e _ (by decide)]; exact g6.ram.decimal
  · have := g.aligned
    unfold Smb.Bound.Sweep.Aligned at this ⊢
    rw [e _ (by decide)]; exact this
  · exact g.phase.drift dr (fun a ha => e a (by revert a; decide)) (.inr (e _ (by decide))) (.inr (.inl (e _ (by decide)))) (.inl (e _ (by decide)))

theorem Stage.other {F : Nat → X → Nat → Prop} {n : Nat} (s : Stage F n (withOther 0 c)) : Stage F n c := by
  have es : ∀ a ∈ loading.held, c.p.ram a = (withOther 0 c).p.ram a := fun a ha => by
    have : a ≠ 0x762 := by revert a; decide
    simp [withOther, this]
  rcases s with ⟨g, ld, le⟩ | g
  · exact .first (g.other v walk_other) (ld.congr es) (le.congr es)
  · exact .second (g.other v near_other)
end

/-- In normal control the stage is the first or the second, and both have `walk`'s cells at a start. -/
theorem Restart.first {c : Plan.Core} (h : Restart c) (o : ∀ d ∈ openers, c.p.ram d.1 = d.2) : Stage Fast 0 c ∧ walk.Mem c.p.ram ∧ c.p.ram 0x0E = 8 := by
  obtain ⟨g, e8⟩ := Pipe.Restart.going h
  exact ⟨(Pipe.Going.surface ⟨g, e8⟩ o).1, g.entry.ram.mem.narrow blank_walk fun d hd => o d (List.mem_of_mem_take hd), e8⟩

/-- **Control at the start of the level.** -/
theorem _root_.Smb.Bound.Sweep.PageStart.surface {o : UInt8} (ho : o = 0 ∨ o = 5) {c : Plan.Core} (h : PageStart o c) :
    Stage Fast 0 c ∧ ¬ Down c.p.ram ∧ Clocked o 0 c.p.ram := by
  have v : c.p.ram 0x762 = 0 ∨ c.p.ram 0x762 = 5 := by rw [h.half]; exact ho
  have e : ∀ a, a ≠ 0x762 → c.p.ram a = (withOther 0 c).p.ram a := fun a ha => by simp [withOther, ha]
  have o' : ∀ d ∈ openers, (withOther 0 c).p.ram d.1 = d.2 := fun d hd => h.layout d (by revert d; decide)
  obtain ⟨s, m, e8⟩ := Restart.first h.restart o'
  have e8 : c.p.ram 0x0E = 8 := (e _ (by decide)).trans e8
  refine ⟨s.other v, ?_, ?_⟩
  · rintro (d | d) <;> rw [e8] at d <;> cases d
  · have := clocked_of (mem_other walk_other m e v) (fun d hd => (e _ (by revert d; decide)).trans (o' d hd)) e8
    rwa [h.half] at this

/-! ## The halfway page -/

/-- **Control at the halfway page**: frame 513 of 1246. -/
theorem _root_.Smb.Bound.Sweep.HalfRestart.surface {c : Plan.Core} (h : HalfRestart c) :
    Stage (Sprint (1320 * 256 + 255) 513) 513 c ∧ ¬ Down c.p.ram ∧ Clocked (c.p.ram 0x762) 0 c.p.ram := by
  have e8 : c.p.ram 0x0E = 8 := h.cells (by decide)
  have en := h.entry
  have edge_ : edge (hc c.p.ram) = true := by
    simp only [edge, HC.L, HC.R, HC.plat, hc, h.cells (a := 0x71A) (v := 5) (by decide), h.cells (a := 0x71C) (v := 0) (by decide),
      h.cells (a := 0x71B) (v := 5) (by decide), h.cells (a := 0x71D) (v := 0xFF) (by decide), h.cells (a := 0x3A1) (v := 0) (by decide)]
    decide
  have shown_ : shown (hc c.p.ram) = true := by
    simp only [shown, HC.D, HC.L, HC.P, hc, h.cells (a := 0x71A) (v := 5) (by decide), h.cells (a := 0x71C) (v := 0) (by decide),
      h.cells (a := 0x6D) (v := 5) (by decide), h.cells (a := 0x86) (v := 0x28) (by decide)]
    decide
  have pc : pace c.p.ram = 1320 * 256 := by
    simp only [pace, q32, HC.D, HC.L, HC.P, hc, h.cells (a := 0x71A) (v := 5) (by decide), h.cells (a := 0x71C) (v := 0) (by decide),
      h.cells (a := 0x6D) (v := 5) (by decide), h.cells (a := 0x86) (v := 0x28) (by decide), h.cells (a := 0x400) (v := 0) (by decide)]
    decide
  refine ⟨.first ⟨en, h.aligned, ?_, by omega, by rw [h.screen]; decide⟩ (h.behind.mono (by decide)) h.lead, ?_, ?_⟩
  · refine .inr (.inr ⟨⟨⟨edge_, shown_, by rw [h.cells (a := 0x57) (v := 0) (by decide)]; decide, ?_⟩, ?_⟩,
      .inr (.inr ⟨e8, fun v _ => ⟨Nat.le_refl _, by rw [pc]; decide⟩, h.cells (by decide), h.cells (by decide), h.cells (by decide)⟩)⟩)
    · refine ⟨?_, ?_⟩
      · rw [h.cells (a := 0x9F) (v := 0) (by decide), h.cells (a := 0x433) (v := 0) (by decide), h.cells (a := 0x70A) (v := 0x28) (by decide)]; decide
      · rw [h.cells (a := 0x1D) (v := 0) (by decide)]; decide
    · unfold stale; rw [h.cells (a := 0x6FF) (v := 0) (by decide)]; decide
  · rintro (d | d) <;> rw [e8] at d <;> cases d
  · exact clocked_of en.ram.mem (fun d hd => h.openers d (by revert d; decide)) e8

#print axioms PageStart.surface
#print axioms HalfRestart.surface
end Smb.Level.Surface
