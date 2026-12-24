import Smb.Sim.SpikeP
import Smb.Sim.Leaf.Handler

/-!
# `ReadJoypads` (`$80E7`) as the run's `joy` piece

L3 writes the joypad bytes `$6FC`/`$6FD` (model cells, whatever was read), `$74A`/`$74B`, `$00` and its stack. The
run piece ends at `$80EA` with the model RAM `r` with the two joypad bytes replaced by what the hardware gave
(`∃ j₁ j₂`). `done_joy`: the `Hyps.joy` field, from `LeafKeeps Inv spec_joypads`.
-/
namespace Smb.Sim
open Smb.Sim.Leaf Smb.Model.Play Smb.Abs

/-- Every model cell other than the joypad bytes is outside L3's footprint and stack area. -/
theorem joy_out : (List.range 0x800).all (fun n => !Mcell n.toUInt16 || n == 0x6FC || n == 0x6FD ||
    (!spec_joypads.F n.toUInt16 && !stackB spec_joypads.s (spec_joypads.depth + 2) n.toUInt16)) = true := by
  native_decide

theorem joy_facts : spec_joypads.domOut = true ∧ spec_joypads.regsTop = true := by native_decide

theorem done_joy {Inv : Ram → Prop} (hK : LeafKeeps Inv spec_joypads) (r : Ram) :
    Run (Stage Inv r 0x80E7 0xFC) [0x80E7, 0x80EA] 0x80EA
      (fun c => ∃ j₁ j₂, Stage Inv ((r.set 0x6FC j₁).set 0x6FD j₂) 0x80EA 0xFC c) := by
  have hseg := segOk_of_check spec_joypads check_joypads
  unfold Run
  have hD : ∀ a, spec_joypads.Dom a = true → dV [0x80E7, 0x80EA] a = true := fun a ha =>
    List.all_eq_true.mp joy_facts.1 a (by simpa [Spec.Dom] using ha)
  refine seg_mono (P := Stage Inv r 0x80E7 0xFC) ?_ hD (fun _ _ _ h => h)
  intro δ _ t hp k hk
  obtain ⟨hb, hg, hq⟩ := hseg δ t ⟨hp.here, spec_joypads.R_of_top joy_facts.2 _,
    ⟨[], by simp [Spec.alts, spec_joypads], by simp [spec_joypads]⟩⟩ k hk
  refine ⟨hb, hg, fun e => ?_⟩
  obtain ⟨hat, hQ, hfr⟩ := hq e
  refine ⟨(Plan.Mach.run k t).p.ram 0x6FC, (Plan.Mach.run k t).p.ram 0x6FD, hat, fun i hi => ?_, hK _ _ hp.inv hQ hfr,
    fun e he => by simp [frameS] at he⟩
  have hlt := Mcell_lt hi
  have hn : i.toNat < 0x800 := UInt16.lt_iff_toNat_lt.mp hlt
  have h := List.all_eq_true.mp joy_out i.toNat (List.mem_range.mpr hn)
  simp only [UInt16.ofNat_toNat, hi, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [Ram.set]
  by_cases h1 : i = 0x6FD
  · simp [h1]; rfl
  · by_cases h2 : i = 0x6FC
    · simp [h2]; rfl
    · simp only [h1, h2, ite_false]
      have h' : spec_joypads.F i = false ∧ stackB spec_joypads.s (spec_joypads.depth + 2) i = false := by
        rcases h with (h | h) | h
        · exact absurd (UInt16.toNat_inj.mp (by simpa using h)) h2
        · exact absurd (UInt16.toNat_inj.mp (by simpa using h)) h1
        · exact h
      rw [hfr i hlt h'.1 (fun hs => by rw [(stackB_iff _ _ _).mpr hs] at h'; exact absurd h'.2 (by simp))]
      exact hp.agree i hi

theorem disj_joy : (invSpecs.all fun L' => disjB spec_joypads L') = true ∧ out778 spec_joypads = true := by
  native_decide

theorem keepsP_joy : LeafKeeps InvQ spec_joypads := keeps_P (invS_keeps_disj _ disj_joy.1) disj_joy.2

end Smb.Sim
