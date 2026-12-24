import Smb.Mach.Abs

/-!
# `minv_step` when the assumed limits depend on the frame

A run's assumption may hold only in some mode (1-1: the VRAM buffer limits in the running game). A region that
protects the mode cells may use them to get the limits. `minv_step` asks for the limits outright; here they may be
derived from the frame after the step.
-/
namespace Smb.Mach
open Smb.Plan Smb.Abs CPU

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

variable {δ : Type} [Device δ]

private theorem nz_i (p v : UInt8) (h : p &&& 4 ≠ 0) : nz p v &&& 4 ≠ 0 := by
  simp only [nz, CPU.FN, CPU.FZ]
  revert h
  bv_decide (config := { enums := false })

theorem minv_step_frame {rom : UInt16 → UInt8} {exit prot : UInt16 → Bool} {g : Global} {T : Table} {ram0 : UInt16 → UInt8}
    {t : Plan.Mach δ} (hchk : checkM rom exit prot g T = true) (h : MInv rom prot g ram0 T t)
    (hx : exit t.p.regs.pc = false) 
    (hA : (∀ i, prot i = true → (CPU.step.run t).2.p.ram i = ram0 i) → AssumedOk g (CPU.step.run t).2.p.ram) :
    MInv rom prot g ram0 T (CPU.step.run t).2 ∧
      ((CPU.step.run t).2.ctrl = t.ctrl ∨ (CPU.step.run t).2.ctrl &&& 0x80 = 0) := by
  obtain ⟨hc, b, hbm, hb⟩ := h
  have hbox := by
    simp only [checkM, boxM, List.all_eq_true, List.mem_range] at hchk
    exact hchk _ (table_at_lt t.p.regs.pc) b hbm
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hbox
  obtain ⟨_, hstep⟩ := hbox
  rw [← hb.pc] at hstep
  have hrel := relM_self t hb.bad
  rcases hstep with h1 | ((⟨h1, h1'⟩ | h1) | ⟨h1, h1'⟩)
  · rw [hx] at h1; simp at h1
  · -- a load that may read anywhere
    have hpcb := hb.pc
    have hok := loadOk_of_box hc hb h1'
    unfold loadBox at h1
    simp only [← hpcb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at h1
    obtain ⟨⟨⟨⟨h0, h2⟩, hk⟩, _⟩, cand, hcm, hcov⟩ := h1
    have hprg : t.p.prg (t.p.regs.pc &&& 0x7FFF) = rom t.p.regs.pc := hc _ h0
    have hb1 : t.p.prg (t.p.regs.pc + 1 &&& 0x7FFF) = rom (t.p.regs.pc + 1) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    have hb2 : t.p.prg (t.p.regs.pc + 2 &&& 0x7FFF) = rom (t.p.regs.pc + 2) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    obtain ⟨v, hv⟩ := load_step hrel h0 h2 (by rw [hprg]; exact hk) (by rw [hprg, hb1, hb2]; exact hok)
      (fun v => nz_i _ v hb.i)
    rw [hprg] at hv
    generalize hkk : decode (rom t.p.regs.pc) = k at *
    have hnext : (eval k 0 0 t.p.regs 0 0 v).regs.pc = (match (generalizing := false) k with | .load _ m => t.p.regs.pc + m.size | _ => t.p.regs.pc) := by
      cases k with
      | load r m => cases r <;> cases m <;> simp [anyLoad] at hk <;> rfl
      | _ => simp [anyLoad] at hk
    refine ⟨⟨code_of_rel hv hc, inv_of_rel hv ⟨cand, ?_, ?_⟩⟩, hv.ctrl⟩
    · show cand ∈ T.at (eval k 0 0 t.p.regs 0 0 v).regs.pc
      rw [hnext]; exact hcm
    · refine load_holds (v := v) hcov hb hnext ?_ ?_ ?_ ?_ ?_ <;>
        (cases k with
         | load r m => cases r <;> cases m <;> simp [anyLoad] at hk <;> first | rfl | (intro h; first | rfl | simp [writesA, writesX, writesY] at h)
         | _ => simp [anyLoad] at hk)
  · -- an ordinary box: the `Plain` step, through the transfer lemma
    obtain ⟨hcode, c, hcm, hcb⟩ := inv_step_box h1 hc hb
    have e := step_p t hcb.bad
    rw [e] at hA
    show (Code rom (CPU.step.run t).2.p ∧ Inv prot g ram0 T (CPU.step.run t).2.p) ∧ _
    rw [e]
    exact ⟨⟨hcode, c, hcm, hcb.holds (hA hcb.frame)⟩, Or.inl (step_ctrl t hcb.bad)⟩
  · -- a hardware store
    have hok := ioOk_of_box hb h1'
    obtain ⟨h0, h2, hk, hio, hinv⟩ := io_box_next hc hb h1
    have hprg : t.p.prg (t.p.regs.pc &&& 0x7FFF) = rom t.p.regs.pc := hc _ h0
    have hb1 : t.p.prg (t.p.regs.pc + 1 &&& 0x7FFF) = rom (t.p.regs.pc + 1) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    have hb2 : t.p.prg (t.p.regs.pc + 2 &&& 0x7FFF) = rom (t.p.regs.pc + 2) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    have hv := io_step hrel h0 h2 hk hio (by rw [hprg, hb1, hb2]; exact hok) hb.i
    exact ⟨⟨code_of_rel hv hc, inv_of_rel hv hinv⟩, hv.ctrl⟩


end Smb.Mach
