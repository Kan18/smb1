import Smb.Model.Game.EntryRel
import Smb.Model.Game.ExtCongr
import Smb.Slice.Frame41

/-! # Returning to the next handler entry

Reuse the RAM footprint of `Slice.exit_of_tail` and the read set of `extRel_congr`.
The three NMI pushes at the idle loop preserve both halves of the game description.
-/
namespace Smb.Model.Game
open Smb.Plan Smb.Sim Smb.Model.Play

theorem abs_enterCore_iff {c : Plan.Core} {g : Game} (hc : Smb.Abs.Code romB c.p)
    (hpc : c.p.regs.pc = idlePC) (hs : c.p.regs.s = 0xFF) (hb : c.p.bad = false) :
    Abs (enterCore c) g ↔ Abs c g := by
  obtain ⟨_, _, _, _, _, _, _, _, keep, _, _⟩ := Smb.Slice.exit_of_tail c hc hpc hs hb
  have agree : AgreeM (enterCore c).p.ram c.p.ram := by
    intro i hi
    apply keep i <;> rintro rfl <;> exact absurd hi (by decide)
  have extEq := @extRel_congr (enterCore c).p.ram c.p.ram g.ext (by
    intro i hi
    apply keep i <;> rintro rfl <;> exact absurd hi (by decide))
  unfold Abs
  rw [canon_of_agreeM agree, extEq]

/-- In play task 3, changing only the pending-write byte of block slot 0 leaves
all model cells unchanged but invalidates the empty extension. -/
theorem pending_block_counterexample :
    ∃ r t : Ram, AgreeM r t ∧ canon r = canon t ∧ ExtRel r {} ∧ ¬ ExtRel t {} := by
  let r : Ram := fun a => if a = 0x770 then 1 else if a = 0x772 then 3 else 0
  let t : Ram := fun a => if a = 0x3EC then 1 else r a
  have agree : AgreeM r t := by
    intro i hi
    have ne : i ≠ 0x3EC := by rintro rfl; exact absurd hi (by decide)
    simp [t, ne]
  exact ⟨r, t, agree, canon_of_agreeM agree, by dsimp only [r]; decide, by dsimp only [t, r]; decide⟩

#print axioms abs_enterCore_iff
#print axioms pending_block_counterexample

end Smb.Model.Game
