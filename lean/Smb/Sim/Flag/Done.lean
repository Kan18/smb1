import Smb.Sim.Flag.Seg
import Smb.Sim.LeafDone
import Smb.Sim.RomLeafDone

/-!
# `FlagpoleRoutine` (`$AF32` → `$AF35`) split on the flag

* `done_flagpole'`: no flag in slot 5 (`$1B` ≠ `$30`), from the leaf `spec_flagpole` with `$1B` ≠ `$30` as a
  run premise (not a clause of the invariant).
* With the flag, off the score path: `flag_stage` (`Flag/Seg.lean`).
* The score path: `Segs.flagPost` (open).
-/
namespace Smb.Sim.Flag
open Smb Smb.Abs Smb.Plan Smb.Sim Smb.Sim.Leaf Smb.Model.Play

theorem flagpole_cover : (List.range 256).all (fun n => n == 0x30 || spec_flagpole.alts.any fun cs =>
    (spec_flagpole.pre ++ cs).all fun c => c.1 == 0x1B && c.2.mem n.toUInt8) = true := by native_decide

theorem pre_flagpole' {Inv : Ram → Prop} : LeafPre (fun x => Inv x ∧ x 0x1B ≠ 0x30) spec_flagpole := by
  intro x hx
  have e := List.all_eq_true.mp flagpole_cover (x 0x1B).toNat (List.mem_range.mpr (UInt8.toNat_lt _))
  have ex : (x 0x1B).toNat.toUInt8 = x 0x1B := UInt8.ofNat_toNat
  have hn : ((x 0x1B).toNat == 0x30) = false := by
    have : (x 0x1B).toNat ≠ 0x30 := fun h => hx.2 (UInt8.toNat_inj.mp (by rw [h]; rfl))
    simpa using this
  rw [ex, hn, Bool.false_or] at e
  obtain ⟨cs, hcs, hall⟩ := List.any_eq_true.mp e
  refine ⟨cs, hcs, fun c hc => ?_⟩
  have := List.all_eq_true.mp hall c hc
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [this.1]; exact this.2

/-- **No flag in slot 5**: `FlagpoleRoutine` leaves the RAM's `Mcell`s as they are. -/
theorem done_flagpole' {Inv : Ram → Prop} (hK : LeafKeeps2 (fun x => Inv x ∧ x 0x1B ≠ 0x30) Inv spec_flagpole) :
    ∀ r, r 0x1B ≠ 0x30 → StSeg Inv r 0xAF32 0xF9 r 0xAF35 0xF9 := fun r h =>
  run_pre (stage_of_spec2 spec_flagpole check_flagpole facts_flagpole.1 facts_flagpole.2.1 facts_flagpole.2.2.1
      facts_flagpole.2.2.2 pre_flagpole' hK r)
    (fun _ hs => stage_and (J := fun x => x 0x1B ≠ 0x30) (fun x ha => by rw [ha 0x1B (by decide)]; exact h) hs)

end Smb.Sim.Flag
