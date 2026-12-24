import Smb.Boot.Start
import Smb.Model.Game.Basic

/-! # Game descriptions at handler entry

The phase mask belongs to the RAM at the boundary being described.
-/

namespace Smb.Model.Game
open Smb.Plan Smb.Model.Play Smb.Sim

def Abs (c : Plan.Core) (g : Game) : Prop :=
  g.ram = canon c.p.ram ∧ ExtRel c.p.ram g.ext

def g₀ : Game := ofRam Smb.Boot.entryRam

def Init (g : Game) : Prop := g = g₀

/-- Agreement on the cells selected by the first RAM suffices. The mode and task are
always selected, and slot 5's ID is selected whenever it controls the flag-Y mask. -/
theorem track_congr {r t : Ram} (h : ∀ a, track r a = true → r a = t a) :
    ∀ a, track r a = track t a := by
  have mode : r 0x770 = t 0x770 := by
    apply h
    by_cases m : r 0x770 = 1 <;> by_cases k : r 0x772 = 0 <;> simp [track, m, k] <;> decide
  have task : r 0x772 = t 0x772 := by
    apply h
    by_cases m : r 0x770 = 1 <;> by_cases k : r 0x772 = 0 <;> simp [track, m, k] <;> decide
  intro a
  by_cases m : r 0x770 = 1 <;> by_cases k : r 0x772 = 0
  all_goals try solve | simp [track, ← mode, ← task, m, k]
  have id := h 0x1B (by simp [track, m, k]; decide)
  simp only [track, ← mode, ← task, ← id]

theorem canon_congr {r t : Ram} (h : ∀ a, track r a = true → r a = t a) :
    canon r = canon t := by
  ext i hi
  simp only [canon, Vector.getElem_ofFn]
  split <;> rename_i ht
  · rw [← track_congr h, ite_eq_left ht, h _ ht]
  · rw [← track_congr h, ite_eq_right ht]

theorem canon_of_agreeM {r t : Ram} (h : AgreeM r t) : canon r = canon t :=
  canon_congr fun a ha => h a (by simp only [track, Bool.and_eq_true] at ha; exact ha.1.1)

/-- A machine description recovers each tracked byte exactly when the model reads it. -/
theorem toRam_eq_of_canon {r : Ram} {g : Game} (hg : g.ram = canon r) {a : UInt16}
    (ha : track r a = true) : toRam g a = r a := by
  have hm : Mcell a = true := by simp only [track, Bool.and_eq_true] at ha; exact ha.1.1
  have hi : a.toNat < 0x800 := UInt16.lt_iff_toNat_lt.mp (Mcell_lt hm)
  simp [toRam, hg, getElem?_pos, hi, canon, ha]

theorem Abs.toRam_eq {c : Plan.Core} {g : Game} (hg : Abs c g) {a : UInt16}
    (ha : track c.p.ram a = true) : toRam g a = c.p.ram a :=
  toRam_eq_of_canon hg.1 ha

theorem canon_eq_iff {r t : Ram} :
    canon r = canon t ↔ ∀ a, track r a = true → r a = t a := by
  refine ⟨fun eq => ?_, canon_congr⟩
  let g := ofRam r
  have hr : ∀ a, track r a = true → r a = toRam g a :=
    fun _ ha => (toRam_eq_of_canon (g := g) rfl ha).symm
  have ht : ∀ a, track t a = true → t a = toRam g a :=
    fun _ ha => (toRam_eq_of_canon (g := g) eq ha).symm
  intro a ha
  have hb : track t a = true := (track_congr ht a).trans ((track_congr hr a).symm.trans ha)
  exact (hr a ha).trans (ht a hb).symm

/-- A staged outcome supplies the canonical bytes. Its invariant on the actual machine
RAM supplies the extension, including fields depending on cells outside Mcell. -/
theorem abs_of_stage {I : Ram → Prop} {r pc s c e} (hs : Stage I r pc s c)
    (he : I c.p.ram → ExtRel c.p.ram e) : Abs c ⟨canon r, e⟩ :=
  ⟨(canon_of_agreeM hs.agree).symm, he hs.inv⟩

theorem abs_start {c : Plan.Core} (hs : Smb.Boot.Start c) : Abs c g₀ := by
  have mem := hs.2.2.2.2
  have mode := mem 0x770 (by decide) (by decide)
  have zero : Smb.Boot.entryRam 0x770 = 0 := by decide +kernel
  constructor
  · apply Eq.symm
    apply canon_congr
    intro a ha
    have hm : Mcell a = true := by simp only [track, Bool.and_eq_true] at ha; exact ha.1.1
    apply mem a (Mcell_lt hm)
    intro hf
    simp only [Smb.Boot.freeCells, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · simp [track, joyCell] at ha
    · exact absurd hm (by decide)
  · simp [ExtRel, playPhase, mode, zero, g₀, ofRam]
    rfl

theorem initial_description {c : Plan.Core} (hs : Smb.Boot.Start c) :
    ∃ g, Abs c g ∧ Init g := ⟨g₀, abs_start hs, rfl⟩

/-- Title RAM contains $02 at $710. This Mcell is absent from the title mask, so a
boot description cannot initialize a Stage using the zero-filled model RAM for all Mcell. -/
theorem start_not_agreeM_toRam {c : Plan.Core} (hs : Smb.Boot.Start c) :
    ¬ AgreeM c.p.ram (toRam g₀) := by
  intro agree
  have raw := hs.2.2.2.2 0x710 (by decide) (by decide)
  have cell := agree 0x710 (by decide)
  have machine : Smb.Boot.entryRam 0x710 = 2 := by decide +kernel
  have model : toRam g₀ 0x710 = 0 := by
    have mask : track Smb.Boot.entryRam 0x710 = false := by decide +kernel
    simp [toRam, g₀, ofRam, canon, mask]
  rw [raw, machine, model] at cell
  contradiction

#print axioms start_not_agreeM_toRam
#print axioms canon_eq_iff
#print axioms initial_description
#print axioms abs_of_stage

end Smb.Model.Game
