import Smb.Mach.Abs
import Smb.Symbolic
import Smb.Mach.Sim

namespace Smb.Slice
open Smb.Symbolic

theorem pla_817B (u : Plain) (hpc : u.regs.pc = 0x817B) (hs : u.regs.s = 0xFB) (hb : u.bad = false)
    (hop : u.prg 0x017B = 0x68) (hi : u.regs.p &&& 4 ≠ 0) :
    let v := (CPU.step.run u).2
    v.regs.pc = 0x817C ∧ v.regs.a = u.ram 0x1FC ∧ v.regs.x = u.regs.x ∧ v.regs.y = u.regs.y ∧ v.regs.s = 0xFC ∧
      v.regs.p &&& 4 ≠ 0 ∧ v.ram = u.ram ∧ v.prg = u.prg ∧ v.bad = false := by
  obtain ⟨⟨pc, a, x, y, s, p⟩, ram, prg, cyc, bad⟩ := u
  simp only at hpc hs hb hop hi ⊢
  subst hpc hs hb
  have hi' : (p &&& 4 == 0) = false := by simpa using hi
  sym_exec [CPU.stepTail, hop, hi']
  simp only [true_and, and_true]
  exact hi

theorem ora_817C (u : Plain) (hpc : u.regs.pc = 0x817C) (hb : u.bad = false)
    (hop : u.prg 0x017C = 0x09) (hop1 : u.prg 0x017D = 0x80) (hi : u.regs.p &&& 4 ≠ 0) :
    let v := (CPU.step.run u).2
    v.regs.pc = 0x817E ∧ v.regs.a = u.regs.a ||| 0x80 ∧ v.regs.x = u.regs.x ∧ v.regs.y = u.regs.y ∧ v.regs.s = u.regs.s ∧
      v.regs.p &&& 4 ≠ 0 ∧ v.ram = u.ram ∧ v.prg = u.prg ∧ v.bad = false := by
  obtain ⟨⟨pc, a, x, y, s, p⟩, ram, prg, cyc, bad⟩ := u
  simp only at hpc hb hop hop1 hi ⊢
  subst hpc hb
  have hi' : (p &&& 4 == 0) = false := by simpa using hi
  sym_exec [CPU.stepTail, hop, hop1, hi']
  simp only [true_and, and_true]
  first | exact hi | (revert hi; bv_decide)

theorem rti_8181 (u : Plain) (hpc : u.regs.pc = 0x8181) (hs : u.regs.s = 0xFC) (hb : u.bad = false)
    (hop : u.prg 0x0181 = 0x40) (hi : u.ram 0x1FD &&& 4 ≠ 0) (hlo : u.ram 0x1FE = 0x57) (hhi : u.ram 0x1FF = 0x80) :
    let v := (CPU.step.run u).2
    v.regs.pc = 0x8057 ∧ v.regs.a = u.regs.a ∧ v.regs.x = u.regs.x ∧ v.regs.y = u.regs.y ∧ v.regs.s = 0xFF ∧
      v.regs.p = (u.ram 0x1FD &&& 0xEF) ||| 0x20 ∧ v.ram = u.ram ∧ v.prg = u.prg ∧ v.bad = false := by
  obtain ⟨⟨pc, a, x, y, s, p⟩, ram, prg, cyc, bad⟩ := u
  simp only at hpc hs hb hop hi hlo hhi ⊢
  subst hpc hs hb
  sym_exec [CPU.stepTail, hop, hlo, hhi]
  simp only [true_and, and_true]
  first | (revert hi; bv_decide) | trace_state

theorem nmi_8057 (u : Plain) (hpc : u.regs.pc = 0x8057) (hs : u.regs.s = 0xFF) (hb : u.bad = false)
    (hv0 : u.prg 0x7FFA = 0x82) (hv1 : u.prg 0x7FFB = 0x80) :
    let v := (CPU.nmi.run u).2
    v.regs.pc = 0x8082 ∧ v.regs.a = u.regs.a ∧ v.regs.x = u.regs.x ∧ v.regs.y = u.regs.y ∧ v.regs.s = 0xFC ∧
      v.regs.p = u.regs.p ||| 4 ∧ v.ram 0x1FF = 0x80 ∧ v.ram 0x1FE = 0x57 ∧ v.ram 0x1FD = (u.regs.p &&& 0xEF) ||| 0x20 ∧
      (∀ i, i ≠ 0x1FD → i ≠ 0x1FE → i ≠ 0x1FF → v.ram i = u.ram i) ∧ v.prg = u.prg ∧ v.bad = false := by
  obtain ⟨⟨pc, a, x, y, s, p⟩, ram, prg, cyc, bad⟩ := u
  simp only at hpc hs hb hv0 hv1 ⊢
  subst hpc hs hb
  sym_exec [hv0, hv1]
  simp only [true_and, and_true]
  intro i h1 h2 h3
  simp [h1, h2, h3]

/-! ## On `Mach δ` -/

section Mach
open Smb.Plan Smb.Abs Smb.Mach
variable {δ : Type} [Device δ] {c0 : UInt8}

theorem msim_nmi : MSim (CPU.nmi (σ := Plan.Mach δ)) (CPU.nmi (σ := Plain)) := by msim_tac

/-- `enterCore` is the plain machine's NMI sequence, when that does not go `bad`. -/
theorem enterCore_p (c : Plan.Core) (h : (CPU.nmi.run c.p).2.bad = false) :
    (Plan.enterCore c).p = (CPU.nmi.run c.p).2 ∧ (Plan.enterCore c).ctrl = c.ctrl :=
  ⟨((msim_nmi (δ := Unit)).2 (c.on ()) h).2.1, ((msim_nmi (δ := Unit)).2 (c.on ()) h).2.2⟩

theorem relM_write_ctrl {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (b : UInt8) :
    RelM b (Plan.Mach.write t 0x2000 b) u ∧ (Plan.Mach.write t 0x2000 b).ctrl = b := by
  have hr : Plain.inRam 0x2000 = false := by decide
  have hc : Plan.Mach.isCtrl 0x2000 = true := by decide
  have hw : (Plan.Mach.write t 0x2000 b).ctrl = b := by simp [Plan.Mach.write, hc]
  refine ⟨⟨h.regs, ?_, h.prg, ?_, Or.inl hw⟩, hw⟩
  · show (fun i => bif Plain.inRam 0x2000 && i == 0x2000 &&& 0x7FF then b else t.p.ram i) = u.ram
    simp only [hr, Bool.false_and, cond_false]
    exact h.ram
  · show (t.p.bad || ((0x2000 : UInt16) == 0x4015 && b &&& 0x10 != 0) || ((0x2000 : UInt16) == 0x4014 && b == 0x40)) = false
    rw [h.bad]; simp (config := { decide := true })

/-- The tail's `sta $2000`, whatever `A` holds. -/
theorem sta_817E {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (hpc : u.regs.pc = 0x817E)
    (hop : u.prg 0x017E = 0x8D) (hb1 : u.prg 0x017F = 0x00) (hb2 : u.prg 0x0180 = 0x20) (hi : u.regs.p &&& 4 ≠ 0) :
    RelM u.regs.a (CPU.step.run t).2 { u with regs := { u.regs with pc := 0x8181 } } ∧
      (CPU.step.run t).2.ctrl = u.regs.a := by
  have h0 : 0x8000 ≤ u.regs.pc := by rw [hpc]; decide
  have hf := h.fetch h0
  rw [Smb.Mach.step_split, hf.1, hpc]
  rw [show (0x817E : UInt16) &&& 0x7FFF = 0x017E from rfl, hop, Smb.Mach.tail_8d]
  generalize (CPU.fetch.run t).2 = t1 at hf
  have hf2 := hf.2.fetch16 (by simp only [hpc]; decide) (by simp only [hpc]; decide)
  simp only [hpc] at hf2
  rw [show (0x817E + 1 : UInt16) &&& 0x7FFF = 0x017F from rfl, show (0x817E + 1 + 1 : UInt16) &&& 0x7FFF = 0x0180 from rfl,
    hb1, hb2] at hf2
  have e : Abs.base 0x00 0x20 = 0x2000 := by decide
  rw [e] at hf2
  obtain ⟨hv, hr⟩ := hf2
  have hreg : Bus.regs (CPU.fetch16.run t1).2 = { u.regs with pc := 0x817E + 1 + 2 } := hr.regs
  rw [hv, hreg]
  have hw := relM_write_ctrl hr u.regs.a
  have hw' := hw.1.congr (u' := { u with regs := { u.regs with pc := 0x8181 } }) rfl rfl rfl
  rw [Smb.Mach.checks_id hw' hi]
  exact ⟨hw', hw.2⟩

private theorem nz_i' (p v : UInt8) (h : p &&& 4 ≠ 0) : nz p v &&& 4 ≠ 0 := by
  simp only [nz, CPU.FN, CPU.FZ]
  revert h
  bv_decide (config := { enums := false })

/-- The tail's `lda $2002`: some value, any device. -/
theorem lda_8178 {t : Plan.Mach δ} {u : Plain} (h : RelM c0 t u) (hpc : u.regs.pc = 0x8178)
    (hop : u.prg 0x0178 = 0xAD) (hb1 : u.prg 0x0179 = 0x02) (hb2 : u.prg 0x017A = 0x20) (hi : u.regs.p &&& 4 ≠ 0) :
    ∃ v, RelM c0 (CPU.step.run t).2 { u with regs := { u.regs with pc := 0x817B, a := v, p := nz u.regs.p v } } := by
  have e0 : u.prg (u.regs.pc &&& 0x7FFF) = 0xAD := by rw [hpc]; exact hop
  have e1 : u.prg (u.regs.pc + 1 &&& 0x7FFF) = 0x02 := by rw [hpc]; exact hb1
  have e2 : u.prg (u.regs.pc + 2 &&& 0x7FFF) = 0x20 := by rw [hpc]; exact hb2
  have hd : decode 0xAD = .load .a .abs := by decide
  obtain ⟨v, hv⟩ := Smb.Mach.load_step h (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [e0, hd]; rfl)
    (by rw [e0, e1, e2, hd]; simp only [loadOkState]; decide) (fun v => nz_i' _ v hi)
  refine ⟨v, hv.congr ?_ rfl rfl⟩
  rw [e0, hd]
  simp only [eval, hpc]
  rfl

/-- The tail's code: `lda $2002; pla; ora #$80; sta $2000; rti` at `$8178`. -/
def TailCode (prg : UInt16 → UInt8) : Prop :=
  prg 0x0178 = 0xAD ∧ prg 0x0179 = 0x02 ∧ prg 0x017A = 0x20 ∧ prg 0x017B = 0x68 ∧ prg 0x017C = 0x09 ∧
  prg 0x017D = 0x80 ∧ prg 0x017E = 0x8D ∧ prg 0x017F = 0x00 ∧ prg 0x0180 = 0x20 ∧ prg 0x0181 = 0x40

/-- What the tail needs of the state at `$8178`. -/
structure TailPre (t : Plan.Mach δ) : Prop where
  pc : t.p.regs.pc = 0x8178
  s : t.p.regs.s = 0xFB
  bad : t.p.bad = false
  i : t.p.regs.p &&& 4 ≠ 0
  code : TailCode t.p.prg
  r1fd : t.p.ram 0x1FD &&& 4 ≠ 0
  r1fe : t.p.ram 0x1FE = 0x57
  r1ff : t.p.ram 0x1FF = 0x80

/-- **The tail, on `Mach δ`.** Five instructions from `$8178` return to the idle loop. RAM is kept, no guard trips, and
only the fourth instruction, the store to `$2000`, can turn NMIs on. Any device. -/
theorem tail_run (t : Plan.Mach δ) (h : TailPre t) :
    (∀ q, q ≤ 5 → (Plan.Mach.run q t).p.bad = false ∧ (Plan.Mach.run q t).p.ram = t.p.ram ∧
      (Plan.Mach.run q t).p.prg = t.p.prg) ∧
    (Plan.Mach.run 1 t).p.regs.pc = 0x817B ∧ (Plan.Mach.run 2 t).p.regs.pc = 0x817C ∧
    (Plan.Mach.run 3 t).p.regs.pc = 0x817E ∧ (Plan.Mach.run 4 t).p.regs.pc = 0x8181 ∧
    (Plan.Mach.run 5 t).p.regs.pc = 0x8057 ∧
    ((Plan.Mach.run 1 t).ctrl = t.ctrl ∨ (Plan.Mach.run 1 t).ctrl &&& 0x80 = 0) ∧
    (Plan.Mach.run 2 t).ctrl = (Plan.Mach.run 1 t).ctrl ∧ (Plan.Mach.run 3 t).ctrl = (Plan.Mach.run 2 t).ctrl ∧
    (Plan.Mach.run 5 t).ctrl = (Plan.Mach.run 4 t).ctrl ∧
    (Plan.Mach.run 5 t).p.regs.s = 0xFF ∧ (Plan.Mach.run 5 t).p.regs.x = t.p.regs.x ∧
    (Plan.Mach.run 5 t).p.regs.y = t.p.regs.y ∧
    (Plan.Mach.run 5 t).p.regs.p = (t.p.ram 0x1FD &&& 0xEF) ||| 0x20 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := h.code
  -- 1. `lda $2002`
  obtain ⟨v, h1⟩ := lda_8178 (relM_self t h.bad) h.pc c0 c1 c2 h.i
  generalize e1 : (CPU.step.run t).2 = t1 at h1
  have r1 := h1.regs
  simp only at r1
  -- 2. `pla`
  obtain ⟨p2pc, -, p2x, p2y, p2s, p2i, p2ram, p2prg, b2⟩ := pla_817B t1.p (by rw [r1]) (by rw [r1]; exact h.s) h1.bad
    (by rw [h1.prg]; exact c3) (by rw [r1]; exact nz_i' _ _ h.i)
  have s2 := step_p t1 b2
  have k2 := step_ctrl t1 b2
  generalize e2 : (CPU.step.run t1).2 = t2 at s2 k2
  have prg2 : t2.p.prg = t.p.prg := by rw [s2, p2prg, h1.prg]
  have ram2 : t2.p.ram = t.p.ram := by rw [s2, p2ram, h1.ram]
  -- 3. `ora #$80`
  obtain ⟨p3pc, -, p3x, p3y, p3s, p3i, p3ram, p3prg, b3⟩ := ora_817C t2.p (by rw [s2]; exact p2pc) (by rw [s2]; exact b2)
    (by rw [prg2]; exact c4) (by rw [prg2]; exact c5) (by rw [s2]; exact p2i)
  have s3 := step_p t2 b3
  have k3 := step_ctrl t2 b3
  generalize e3 : (CPU.step.run t2).2 = t3 at s3 k3
  -- 4. `sta $2000`
  have prg3 : t3.p.prg = t.p.prg := by rw [s3, p3prg, prg2]
  have ram3 : t3.p.ram = t.p.ram := by rw [s3, p3ram, ram2]
  have pc3 : t3.p.regs.pc = 0x817E := by rw [s3]; exact p3pc
  have bad3 : t3.p.bad = false := by rw [s3]; exact b3
  have h4 := sta_817E (relM_self t3 bad3) pc3 (by rw [prg3]; exact c6) (by rw [prg3]; exact c7)
    (by rw [prg3]; exact c8) (by rw [s3]; exact p3i)
  generalize e4 : (CPU.step.run t3).2 = t4 at h4
  have r4 := h4.1.regs
  simp only at r4
  have ram4 : t4.p.ram = t.p.ram := by rw [h4.1.ram, ram3]
  have prg4 : t4.p.prg = t.p.prg := by rw [h4.1.prg, prg3]
  -- 5. `rti`
  obtain ⟨p5pc, -, p5x, p5y, p5s, p5p, p5ram, p5prg, b5⟩ := rti_8181 t4.p (by rw [r4]) (by rw [r4, s3, p3s, s2, p2s])
    h4.1.bad (by rw [prg4]; exact c9) (by rw [ram4]; exact h.r1fd) (by rw [ram4]; exact h.r1fe) (by rw [ram4]; exact h.r1ff)
  have s5 := step_p t4 b5
  have k5 := step_ctrl t4 b5
  generalize e5 : (CPU.step.run t4).2 = t5 at s5 k5
  have q1 : Plan.Mach.run 1 t = t1 := e1
  have q2 : Plan.Mach.run 2 t = t2 := by rw [← e2, ← e1]; rfl
  have q3 : Plan.Mach.run 3 t = t3 := by rw [← e3, ← e2, ← e1]; rfl
  have q4 : Plan.Mach.run 4 t = t4 := by rw [← e4, ← e3, ← e2, ← e1]; rfl
  have q5 : Plan.Mach.run 5 t = t5 := by rw [← e5, ← e4, ← e3, ← e2, ← e1]; rfl
  rw [q1, q2, q3, q4, q5]
  refine ⟨?_, by rw [r1], by rw [s2]; exact p2pc, pc3, by rw [r4], by rw [s5]; exact p5pc,
    h1.ctrl, k2, k3, k5, by rw [s5]; exact p5s, ?_, ?_, ?_⟩
  · intro q hq
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h.bad, rfl, rfl⟩
    · rw [q1]; exact ⟨h1.bad, h1.ram, h1.prg⟩
    · rw [q2]; exact ⟨by rw [s2]; exact b2, ram2, prg2⟩
    · rw [q3]; exact ⟨bad3, ram3, prg3⟩
    · rw [q4]; exact ⟨h4.1.bad, ram4, prg4⟩
    · rw [q5, s5]; exact ⟨b5, by rw [p5ram, ram4], by rw [p5prg, prg4]⟩
  · rw [s5, p5x, r4, s3, p3x, s2, p2x, r1]
  · rw [s5, p5y, r4, s3, p3y, s2, p2y, r1]
  · rw [s5, p5p, ram4]

end Mach

end Smb.Slice
