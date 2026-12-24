import Smb.Exec.Game.Sweep
import Smb.Mach.Abs

/-!
# Certifying a sparse transition

The hardware step proof is adapted from Smb.Level.RegionStep.minv_step_frame:
instead of projecting a row from an already closed invariant, apply that row
to a known box and obtain a member of a fresh successor list. All other
theorems are about packing and unpacking masks. No new CPU axioms.
-/
namespace Smb.Bound.Sweep
open Smb.Plan Smb.Abs Smb.Mach CPU

set_option maxRecDepth 4000
variable {δ : Type} [Device δ]

private theorem nz_i (p v : UInt8) (h : p &&& 4 ≠ 0) : nz p v &&& 4 ≠ 0 := by
  simp only [nz, CPU.FN, CPU.FZ]
  revert h
  bv_decide (config := { enums := false })

theorem row_step {rom : Cart} {prot : UInt16 → Bool} {T : Table} {b : Box}
    {t : Plan.Mach δ} (hstep : boxM rom prot #[] T b = true)
    (hc : Code rom t.p) (hb : Holds prot #[] t.p.ram b t.p) :
    MInv rom prot #[] t.p.ram T (CPU.step.run t).2 ∧
      ((CPU.step.run t).2.ctrl = t.ctrl ∨ (CPU.step.run t).2.ctrl &&& 0x80 = 0) := by
  have hrel := relM_self t hb.bad
  simp only [boxM, Bool.and_eq_true, Bool.or_eq_true] at hstep
  rcases hstep with ((⟨h1,h1'⟩ | h1) | ⟨h1,h1'⟩)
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
    obtain ⟨v, hv⟩ := Smb.Mach.load_step hrel h0 h2 (by rw [hprg]; exact hk) (by rw [hprg, hb1, hb2]; exact hok)
      (fun v => nz_i _ v hb.i)
    rw [hprg] at hv
    generalize hkk : decode (rom t.p.regs.pc) = k at *
    have hnext : (eval k 0 0 t.p.regs 0 0 v).regs.pc = (match (generalizing := false) k with | .load _ m => t.p.regs.pc + m.size | _ => t.p.regs.pc) := by
      cases k with
      | load r m => cases r <;> cases m <;> simp [anyLoad] at hk <;> rfl
      | _ => simp [anyLoad] at hk
    refine ⟨⟨Smb.Mach.code_of_rel hv hc, Smb.Mach.inv_of_rel hv ⟨cand, ?_, ?_⟩⟩, hv.ctrl⟩
    · show cand ∈ T.at (eval k 0 0 t.p.regs 0 0 v).regs.pc
      rw [hnext]; exact hcm
    · refine load_holds (v := v) hcov hb hnext ?_ ?_ ?_ ?_ ?_ <;>
        (cases k with
         | load r m => cases r <;> cases m <;> simp [anyLoad] at hk <;> first | rfl | (intro h; first | rfl | simp [writesA, writesX, writesY] at h)
         | _ => simp [anyLoad] at hk)
  · -- an ordinary box: the `Plain` step, through the transfer lemma
    obtain ⟨hcode, c, hcm, hcb⟩ := inv_step_box h1 hc hb
    have e := step_p t hcb.bad
    show (Code rom (CPU.step.run t).2.p ∧ Inv prot #[] t.p.ram T (CPU.step.run t).2.p) ∧ _
    rw [e]
    exact ⟨⟨hcode, c, hcm, hcb.holds (fun _ _ => rfl)⟩, Or.inl (step_ctrl t hcb.bad)⟩
  · -- a hardware store
    have hok := ioOk_of_box hb h1'
    obtain ⟨h0, h2, hk, hio, hinv⟩ := io_box_next hc hb h1
    have hprg : t.p.prg (t.p.regs.pc &&& 0x7FFF) = rom t.p.regs.pc := hc _ h0
    have hb1 : t.p.prg (t.p.regs.pc + 1 &&& 0x7FFF) = rom (t.p.regs.pc + 1) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    have hb2 : t.p.prg (t.p.regs.pc + 2 &&& 0x7FFF) = rom (t.p.regs.pc + 2) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    have hv := Smb.Mach.io_step hrel h0 h2 hk hio (by rw [hprg, hb1, hb2]; exact hok) hb.i
    exact ⟨⟨Smb.Mach.code_of_rel hv hc, Smb.Mach.inv_of_rel hv hinv⟩, hv.ctrl⟩


/-- A concrete state covered by a register/whole-RAM mask. -/
abbrev Fits (s : Node) (p : Plain) : Prop :=
  Holds (fun _ => false) s.g p.ram (s.view []) p

theorem Fits.source {s : Node} {p : Plain} (h : Fits s p)
    (rd : List UInt16) (prot : UInt16 → Bool) : Holds prot #[] p.ram (s.view rd) p := by
  refine ⟨h.pc, h.sp, h.a, h.x, h.y, h.p, h.i, h.bad, ?_, fun _ => rfl, fun _ _ => rfl⟩
  intro c hc
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
  exact h.glob a

private theorem at_write (g : Global) (i j : UInt16) (v : VS) :
    gAt (g.setIfInBounds j.toNat v) i =
      if i = j then (if i.toNat < g.size then v else .top) else gAt g i := by
  by_cases h : i = j
  · subst j
    by_cases d : i.toNat < g.size <;> simp [gAt, Array.getD, Array.setIfInBounds, d]
  · have ne : j.toNat ≠ i.toNat := fun e => h (UInt16.toNat_inj.mp e.symm)
    by_cases d : i.toNat < g.size <;> simp [gAt, Array.getD, d, ne, h]

theorem paint_mem {g : Global} {l : Cells} {i : UInt16} {v : UInt8}
    (hold : ∀ t, (i,t) ∈ l → t.mem v = true)
    (unchanged : (∀ t, (i,t) ∉ l) → (gAt g i).mem v = true) :
    (gAt (paint g l) i).mem v = true := by
  induction l generalizing g with
  | nil => exact unchanged (by simp)
  | cons a l ih =>
    obtain ⟨j,t⟩ := a
    refine ih (fun u hu => hold u (.tail _ hu)) ?_
    intro absent
    rw [at_write]
    split
    · subst j
      split
      · exact hold t (.head _)
      · rfl
    · rename_i ne
      exact unchanged (by intro u; simp [ne, absent])

theorem Fits.target {s : Node} {u p : Plain} {wr : List UInt16} {b : Box}
    (h : Fits s p) (hb : Holds (protect wr) #[] p.ram b u) :
    Fits (s.post wr b) u := by
  refine ⟨hb.pc, hb.sp, hb.a, hb.x, hb.y, hb.p, hb.i, hb.bad, by simp [Node.view], ?_, ?_⟩
  · intro i
    refine paint_mem (fun t ht => hb.cells (i,t) ht) (fun _ => ?_)
    refine paint_mem ?_ ?_
    · intro t ht
      obtain ⟨a,_,e⟩ := List.mem_map.mp ht
      cases e
      rfl
    · intro missing
      have hprot : protect wr i = true := by
        have ne : i ∉ wr := fun hi => missing .top (List.mem_map.mpr ⟨i,hi,rfl⟩)
        simp [protect,ne]
      rw [hb.frame i hprot]
      exact h.glob i
  · simp

theorem advance_sound {s : Node} {rom : Cart} {t : Plan.Mach δ} {next : List Node}
    (hc : Code rom t.p) (h : Fits s t.p) (ok : advance rom s = some next) :
    (Code rom (CPU.step.run t).2.p ∧ ∃ u ∈ next, Fits u (CPU.step.run t).2.p) ∧
    ((CPU.step.run t).2.ctrl = t.ctrl ∨ (CPU.step.run t).2.ctrl &&& 0x80 = 0) := by
  simp only [advance] at ok
  split at ok
  · rename_i chk
    cases ok
    let q := s.guess rom
    have checked : boxM rom (protect q.wr) #[] (spread q.bs) (s.view q.rd) = true := chk
    obtain ⟨⟨cart,b,hb,post⟩,ctrl⟩ := row_step checked hc (h.source q.rd _)
    rw [lookup_spread] at hb
    exact ⟨⟨cart,_,List.mem_map_of_mem hb,h.target post⟩,ctrl⟩
  · contradiction

#print axioms advance_sound
end Smb.Bound.Sweep
