import Smb.Sim.EntryPrologueSuffix
import Smb.Hardware.FixProof

/-! The five instructions from the hardware prologue on the arbitrary-device
machine. The first four access RAM and ROM only. The last writes PPUCTRL. -/
namespace Smb.Sim.EntryPrologue
open Smb.Abs Smb.Plan Smb.Slice Smb.Mach Smb.Hardware Smb.Model.Play Smb.Symbolic

private def firstBytes (f : UInt16 → UInt8) : Prop :=
  f 0x82 = 0xAD ∧ f 0x83 = 0x78 ∧ f 0x84 = 7 ∧ f 0x85 = 0x29 ∧
  f 0x86 = 0x7F ∧ f 0x87 = 0x8D ∧ f 0x88 = 0x78 ∧ f 0x89 = 7 ∧
  f 0x8A = 0x29 ∧ f 0x8B = 0x7E ∧ f 0x8C = 0x8D ∧ f 0x8D = 0 ∧ f 0x8E = 0x20

private theorem bytes {u : Plain} (hc : Code Slice.rom u) : firstBytes u.prg := by
  unfold firstBytes
  simp (disch := decide) only [code_prg hc, UInt16.reduceAdd]
  exact ⟨FixHyp.prg_82, FixHyp.prg_83, FixHyp.prg_84, FixHyp.prg_85, FixHyp.prg_86,
    FixHyp.prg_87, FixHyp.prg_88, FixHyp.prg_89, FixHyp.prg_8a, FixHyp.prg_8b,
    FixHyp.prg_8c, FixHyp.prg_8d, FixHyp.prg_8e⟩

private theorem plainPrefix (u : Plain) (hcode : firstBytes u.prg) (hpc : u.regs.pc = 0x8082)
    (hb : u.bad = false) (hi : u.regs.p &&& 4 ≠ 0)
    (hm : u.ram 0x778 &&& 0x7F = u.ram 0x778) (j : Nat) (hj : j ≤ 4) :
    let v := Plain.run j u
    v.regs.pc = proPC j ∧ v.ram = u.ram ∧ v.prg = u.prg ∧ v.regs.s = u.regs.s ∧
    v.bad = false ∧ v.regs.p &&& 4 ≠ 0 ∧ (j = 4 → v.regs.a = u.ram 0x778 &&& 0x7E) := by
  obtain ⟨b2,b3,b4,b5,b6,b7,b8,b9,ba,bb,-⟩ := hcode
  obtain ⟨⟨pc,a,x,y,s,p⟩, ram, prg, cyc, bad⟩ := u
  simp only at hpc hb hi hm b2 b3 b4 b5 b6 b7 b8 b9 ba bb ⊢
  subst pc bad
  have hi' : (p &&& 4 == 0) = false := by simpa using hi
  have hram : (fun i : UInt16 => bif i == 0x778 then ram 0x778 else ram i) = ram := by
    funext i
    by_cases h : i = 0x778 <;> simp [h]
  have casesJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases casesJ with rfl | rfl | rfl | rfl | rfl <;>
    sym_exec [Plain.run, proPC, CPU.stepTail, hi', b2,b3,b4,b5,b6,b7,b8,b9,ba,bb, hm, hram] <;>
    simp_all

variable {δ : Type} [Device δ] {c0 : UInt8}

/-- Slice.sta_817E at the prologue store, using the same arbitrary-device bus proof. -/
private theorem sta_808C {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (hpc : u.regs.pc = 0x808C)
    (hop : u.prg 0x008C = 0x8D) (hb1 : u.prg 0x008D = 0x00) (hb2 : u.prg 0x008E = 0x20) (hi : u.regs.p &&& 4 ≠ 0) :
    RelM u.regs.a (CPU.step.run t).2 { u with regs := { u.regs with pc := 0x808F } } ∧
      (CPU.step.run t).2.ctrl = u.regs.a := by
  have h0 : 0x8000 ≤ u.regs.pc := by rw [hpc]; decide
  have hf := h.fetch h0
  rw [Smb.Mach.step_split, hf.1, hpc]
  rw [show (0x808C : UInt16) &&& 0x7FFF = 0x008C from rfl, hop, Smb.Mach.tail_8d]
  generalize (CPU.fetch.run t).2 = t1 at hf
  have hf2 := hf.2.fetch16 (by simp only [hpc]; decide) (by simp only [hpc]; decide)
  simp only [hpc] at hf2
  rw [show (0x808C + 1 : UInt16) &&& 0x7FFF = 0x008D from rfl, show (0x808C + 1 + 1 : UInt16) &&& 0x7FFF = 0x008E from rfl,
    hb1, hb2] at hf2
  have e : Abs.base 0x00 0x20 = 0x2000 := by decide
  rw [e] at hf2
  obtain ⟨hv, hr⟩ := hf2
  have hreg : Bus.regs (CPU.fetch16.run t1).2 = { u.regs with pc := 0x808C + 1 + 2 } := hr.regs
  rw [hv, hreg]
  have hw := relM_write_ctrl hr u.regs.a
  have hw' := hw.1.congr (u' := { u with regs := { u.regs with pc := 0x808F } }) rfl rfl rfl
  rw [Smb.Mach.checks_id hw' hi]
  exact ⟨hw', hw.2⟩

/-- Facts at the original instruction indices, including the fifth-step
handoff. RAM equality transports both the model and the hardware stack. -/
structure Prefix (I : Ram → Prop) (r : Ram) (t : Plan.Mach δ) : Prop where
  stage : Stage I r 0x808F 0xFC (Plan.Mach.run 5 t).core
  ram : ∀ j ≤ 5, (Plan.Mach.run j t).p.ram = t.p.ram
  bad : ∀ j ≤ 5, (Plan.Mach.run j t).p.bad = false
  pc : ∀ j < 5, pcAt t j = proPC j
  instr : ∀ j < 5, 0x8000 ≤ pcAt t j ∧ pcAt t j ≠ 0x90CC ∧
    ¬ RmwCtrl t j ∧ pcAt t j ≠ Plan.idlePC

private theorem masked (v : UInt8) (hv : v < 0x80) : v &&& 0x7F = v := by
  bv_decide

private theorem ctrl_off (v : UInt8) : v &&& 0x7E &&& 0x80 = 0 := by bv_decide

theorem «prefix» {I : Ram → Prop} {r : Ram} (t : Plan.Mach δ)
    (hc : Code Slice.rom t.p) (hpc : t.p.regs.pc = 0x8082) (hs : t.p.regs.s = 0xFC)
    (hb : t.p.bad = false) (hi : t.p.regs.p &&& 4 ≠ 0)
    (hm : t.p.ram 0x778 < 0x80) (ha : AgreeM t.p.ram r) (hinv : I t.p.ram) :
    Prefix I r t := by
  have raw := plainPrefix t.p (bytes hc) hpc hb hi (masked _ hm)
  let first (j : Nat) (hj : j ≤ 4) : (Plan.Mach.run j t).p = Plain.run j t.p ∧ (Plan.Mach.run j t).p.bad = false := run_p_le t (raw 4 (by decide)).2.2.2.2.1 hj
  have state (j : Nat) (hj : j ≤ 4) :
      let v := (Plan.Mach.run j t).p
      v.regs.pc = proPC j ∧ v.ram = t.p.ram ∧ v.prg = t.p.prg ∧ v.regs.s = t.p.regs.s ∧
      v.bad = false ∧ v.regs.p &&& 4 ≠ 0 ∧ (j = 4 → v.regs.a = t.p.ram 0x778 &&& 0x7E) := by
    rw [(first j hj).1]
    exact raw j hj
  let u := Plan.Mach.run 4 t
  obtain ⟨pc4, ram4, prg4, sp4, bad4, i4, a4⟩ := state 4 (by decide)
  have code4 : Code Slice.rom u.p := fun a h => by rw [show u.p.prg = t.p.prg from prg4]; exact hc a h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,bc,bd,be⟩ := bytes code4
  have last := sta_808C (relM_self u bad4) pc4 bc bd be i4
  rw [← run_succ] at last
  obtain ⟨endRel, endCtrl⟩ := last
  have ram5 := endRel.ram.trans ram4
  have reg5 := endRel.regs
  have here : At 0x808F 0xFC (Plan.Mach.run 5 t).core := by
    refine ⟨congrArg Regs.pc reg5, ?_, endRel.bad, ?_, ?_, ?_⟩
    · intro a h
      change (Plan.Mach.run 5 t).p.prg _ = _
      rw [endRel.prg]; exact code4 a h
    · change (Plan.Mach.run 5 t).p.regs.p &&& 4 ≠ 0
      rw [reg5]; exact i4
    · change (Plan.Mach.run 5 t).ctrl &&& 0x80 = 0
      rw [endCtrl, a4 rfl]; exact ctrl_off _
    · exact (congrArg Regs.s reg5).trans (sp4.trans hs)
  refine ⟨⟨here, ram5.symm ▸ ha, ram5.symm ▸ hinv, by intro e he; simp [frameS] at he⟩, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | h
    · exact ram5
    · exact (state j (by omega)).2.1
  · intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | h
    · exact endRel.bad
    · exact (first j (by omega)).2
  · intro j hj; exact (state j (by omega)).1
  · intro j hj
    have st := state j (by omega)
    have cd : Code Slice.rom (Plan.Mach.run j t).p := fun a h => by rw [st.2.2.1]; exact hc a h
    change 0x8000 ≤ (Plan.Mach.run j t).p.regs.pc ∧ _
    have pcj : pcAt t j = proPC j := st.1
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases casesJ with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by rw [st.1]; decide, by rw [pcj]; decide, ?_, by rw [pcj]; decide⟩
    all_goals
      have op := (memAt_rom cd _ (by rw [st.1]; decide)).trans (congrArg Slice.rom st.1)
      first
        | exact not_rmw_of_op (op.trans FixHyp.prg_82) (by decide) (by decide)
        | exact not_rmw_of_op (op.trans FixHyp.prg_85) (by decide) (by decide)
        | exact not_rmw_of_op (op.trans FixHyp.prg_87) (by decide) (by decide)
        | exact not_rmw_of_op (op.trans FixHyp.prg_8a) (by decide) (by decide)
        | exact not_rmw_of_op (op.trans FixHyp.prg_8c) (by decide) (by decide)

theorem Prefix.regPc {I r} {t : Plan.Mach δ} (h : Prefix I r t) (k : Nat) (hk : k ≤ 5) :
    RegPc δ t k := by
  refine ⟨⟨fun j hj hjk => by omega, ?_, fun j hj => (h.instr j (by omega)).2.2.1⟩,
    fun j hj => (h.instr j (by omega)).1⟩
  intro i j hij hj hclear
  exact False.elim ((h.instr i (by omega)).2.1 hclear.1)

#print axioms «prefix»
#print axioms Prefix.regPc
end Smb.Sim.EntryPrologue
