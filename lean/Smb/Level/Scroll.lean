import Smb.Level.Thru
import Smb.Sim.Reader.Record

/-!
# The instructions that move the screen

`$AFC8` to `$AFE2`: `clc; adc $73D; sta $73D; tya; clc; adc $71C; sta $71C; sta $73F; lda $71A; adc #0; sta $71A`. They
add the scroll amount, in A and Y, to the count `$73D` and to the screen's position, page `$71A` and column `$71C`. A table of bounds cannot say "plus A", so these are proved directly.
-/
namespace Smb.Level.Scroll
open Smb Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Sim Smb.Sim.Reader

/-- The CPU is at these registers and this RAM, with no fault and interrupts off. -/
structure Is (prg : Ram) (r : Regs) (ram : Ram) (c : Plan.Core) : Prop where
  regs : c.p.regs = r
  ram : c.p.ram = ram
  prg : c.p.prg = prg
  bad : c.p.bad = false
  nmi : c.ctrl &&& 0x80 = 0

/-- One instruction, then the rest. -/
theorem one {S : Spec} {V : List UInt16} {prg : Ram} {r r' : Regs} {ram ram' : Ram} {Q : Plan.Core → Prop}
    (e : nxt prg r ram = some (r', ram')) (quiet : S.out ram = false)
    (hpc : r.pc ≠ 0x8178 ∧ r.pc ≠ Plan.idlePC ∧ r.pc ∉ V) (next : ∀ c, Is prg r' ram' c → Thru S V c Q) :
    ∀ c, Is prg r ram c → Thru S V c Q := by
  intro c h δ _ t e0 k hk
  subst e0
  have hm : MS prg t r ram := ⟨h.regs, h.ram, h.prg, h.bad, h.nmi⟩
  have pc0 : pcAt t 0 = r.pc := congrArg Regs.pc h.regs
  have q0 : S.out (Mach.run 0 t).p.ram = false := by rw [show (Mach.run 0 t).p.ram = ram from h.ram]; exact quiet
  obtain ⟨hn, hg⟩ := ms_step hm e
  rcases k with _ | k
  · refine Or.inl ⟨⟨fun j hj => ?_, fun j hj => ?_, fun j hj => by omega, fun j hj => by omega⟩, ?_, ?_⟩
    · rw [Nat.le_zero.1 hj]; exact h.bad
    · rw [Nat.le_zero.1 hj]; exact q0
    · rw [pc0]; exact hpc.1
    · rw [pc0]; exact hpc.2.1
  · have hn' : MS prg (Mach.run 1 t) r' ram' := hn
    have first (s : S.out (Mach.run 1 t).p.ram = false) : Sound S V t 1 := by
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact h.bad
        · exact hn'.bad
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact q0
        · exact s
      · obtain rfl : j = 0 := by omega
        exact hg
      · obtain rfl : j = 0 := by omega
        rw [pc0]; exact hpc
    have hk' : S.Clean t (1 + k) := by rw [Nat.add_comm]; exact hk
    rcases next _ ⟨hn'.regs, hn'.ram, hn'.prg, hn'.bad, hn'.nmi⟩ δ (Mach.run 1 t) rfl k (clean_add hk') with
      ⟨s, a, b⟩ | ⟨m, hmk, s, q⟩
    · rw [Nat.add_comm]
      exact Or.inl ⟨(first (s.quiet 0 (Nat.zero_le _))).add s, by rw [pcAt_add]; exact a, by rw [pcAt_add]; exact b⟩
    · exact Or.inr ⟨1 + m, by omega, (first (s.quiet 0 (Nat.zero_le _))).add s, by rw [mach_run_add]; exact q⟩

def codeAt : List (UInt16 × UInt8) :=
  [(0xAFC8, 0x18), (0xAFC9, 0x6D), (0xAFCA, 0x3D), (0xAFCB, 7), (0xAFCC, 0x8D), (0xAFCD, 0x3D), (0xAFCE, 7), (0xAFCF, 0x98),
   (0xAFD0, 0x18), (0xAFD1, 0x6D), (0xAFD2, 0x1C), (0xAFD3, 7), (0xAFD4, 0x8D), (0xAFD5, 0x1C), (0xAFD6, 7),
   (0xAFD7, 0x8D), (0xAFD8, 0x3F), (0xAFD9, 7), (0xAFDA, 0xAD), (0xAFDB, 0x1A), (0xAFDC, 7), (0xAFDD, 0x69),
   (0xAFDE, 0), (0xAFDF, 0x8D), (0xAFE0, 0x1A), (0xAFE1, 7)]

theorem rom_code : codeAt.all (fun q => romB q.1 == q.2) = true := by native_decide

/-- RAM after the seven instructions. -/
def after (a : UInt8) (m : Ram) : Ram :=
  let lo := a + m 0x71C
  upd (upd (upd m 0x71C lo) 0x73F lo) 0x71A (m 0x71A + (if a.toNat + (m 0x71C).toNat < 256 then 0 else 1))

/-- The code bytes, as the plain model reads them. -/
def Bytes (prg : Ram) : Prop := ∀ q ∈ codeAt, prg (q.1 &&& 0x7FFF) = q.2

theorem bytes {s : Plain} (hc : Code romB s) : Bytes s.prg := fun q hq => by
  have h := List.all_eq_true.1 rom_code q hq
  have r : ∀ q ∈ codeAt, 0x8000 ≤ q.1 := by decide
  exact (hc _ (r q hq)).trans (by simpa using h)

set_option hygiene false in
macro "ins" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp [nxt, pl, b1Of, b2Of, evalS, loOf, hiOf, vOf, hi, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
      accessOk, eval, Mode.size, Reader.applyW_nil, ptrAddrs, ptrCells, operandAddr, ea, Plain.memRead, Plain.inRam,
      base_split, nz_nz, regOf, Mach.storeOk, nz_i, applyW_cons, alu_4, nz_4, $ls,*]
  try simp [Mach.storeOk, Plain.memRead, Plain.inRam, Reader.applyW_nil, applyW_cons, nz_i, alu_4, nz_4, $ls,*]))

theorem b1C : base 0x1C 7 = 0x71C := by decide
theorem b3F : base 0x3F 7 = 0x73F := by decide
theorem b1A : base 0x1A 7 = 0x71A := by decide


theorem b3D : base 0x3D 7 = 0x73D := by decide

section
set_option maxRecDepth 20000
variable {prg : Ram} (hb : Bytes prg) (a x y s p : UInt8) (m : Ram) (hi : p &&& 4 ≠ 0)
include hb hi

theorem j0 : nxt prg ⟨0xAFC8, a, x, y, s, p⟩ m = some (⟨0xAFC9, a, x, y, s, p &&& ~~~1⟩, m) := by
  have h0 : prg 0x2FC8 = 0x18 := by simpa using hb (0xAFC8, 0x18) (by simp [codeAt])
  have e : (p &&& ~~~(1 : UInt8)) &&& 4 = p &&& 4 := by bv_decide
  ins [h0, e]

theorem j1 : nxt prg ⟨0xAFC9, a, x, y, s, p⟩ m =
    some (⟨0xAFCC, (aluFn 3 a (m 0x73D) p).1, x, y, s, (aluFn 3 a (m 0x73D) p).2⟩, m) := by
  have h0 : prg 0x2FC9 = 0x6D := by simpa using hb (0xAFC9, 0x6D) (by simp [codeAt])
  have h1 : prg 0x2FCA = 0x3D := by simpa using hb (0xAFCA, 0x3D) (by simp [codeAt])
  have h2 : prg 0x2FCB = 7 := by simpa using hb (0xAFCB, 7) (by simp [codeAt])
  ins [h0, h1, h2, b3D]

theorem j2 : nxt prg ⟨0xAFCC, a, x, y, s, p⟩ m = some (⟨0xAFCF, a, x, y, s, p⟩, upd m 0x73D a) := by
  have h0 : prg 0x2FCC = 0x8D := by simpa using hb (0xAFCC, 0x8D) (by simp [codeAt])
  have h1 : prg 0x2FCD = 0x3D := by simpa using hb (0xAFCD, 0x3D) (by simp [codeAt])
  have h2 : prg 0x2FCE = 7 := by simpa using hb (0xAFCE, 7) (by simp [codeAt])
  ins [h0, h1, h2, b3D]

theorem j3 : nxt prg ⟨0xAFCF, a, x, y, s, p⟩ m = some (⟨0xAFD0, y, x, y, s, nz p y⟩, m) := by
  have h0 : prg 0x2FCF = 0x98 := by simpa using hb (0xAFCF, 0x98) (by simp [codeAt])
  ins [h0]

theorem i0 : nxt prg ⟨0xAFD0, a, x, y, s, p⟩ m = some (⟨0xAFD1, a, x, y, s, p &&& ~~~1⟩, m) := by
  have h0 : prg 0x2FD0 = 0x18 := by simpa using hb (0xAFD0, 0x18) (by simp [codeAt])
  have e : (p &&& ~~~(1 : UInt8)) &&& 4 = p &&& 4 := by bv_decide
  ins [h0, e]

theorem i1 : nxt prg ⟨0xAFD1, a, x, y, s, p⟩ m =
    some (⟨0xAFD4, (aluFn 3 a (m 0x71C) p).1, x, y, s, (aluFn 3 a (m 0x71C) p).2⟩, m) := by
  have h0 : prg 0x2FD1 = 0x6D := by simpa using hb (0xAFD1, 0x6D) (by simp [codeAt])
  have h1 : prg 0x2FD2 = 0x1C := by simpa using hb (0xAFD2, 0x1C) (by simp [codeAt])
  have h2 : prg 0x2FD3 = 7 := by simpa using hb (0xAFD3, 7) (by simp [codeAt])
  ins [h0, h1, h2, b1C, b3F, b1A]

theorem i2 : nxt prg ⟨0xAFD4, a, x, y, s, p⟩ m = some (⟨0xAFD7, a, x, y, s, p⟩, upd m 0x71C a) := by
  have h0 : prg 0x2FD4 = 0x8D := by simpa using hb (0xAFD4, 0x8D) (by simp [codeAt])
  have h1 : prg 0x2FD5 = 0x1C := by simpa using hb (0xAFD5, 0x1C) (by simp [codeAt])
  have h2 : prg 0x2FD6 = 7 := by simpa using hb (0xAFD6, 7) (by simp [codeAt])
  ins [h0, h1, h2, b1C, b3F, b1A]

theorem i3 : nxt prg ⟨0xAFD7, a, x, y, s, p⟩ m = some (⟨0xAFDA, a, x, y, s, p⟩, upd m 0x73F a) := by
  have h0 : prg 0x2FD7 = 0x8D := by simpa using hb (0xAFD7, 0x8D) (by simp [codeAt])
  have h1 : prg 0x2FD8 = 0x3F := by simpa using hb (0xAFD8, 0x3F) (by simp [codeAt])
  have h2 : prg 0x2FD9 = 7 := by simpa using hb (0xAFD9, 7) (by simp [codeAt])
  ins [h0, h1, h2, b1C, b3F, b1A]

theorem i4 : nxt prg ⟨0xAFDA, a, x, y, s, p⟩ m = some (⟨0xAFDD, m 0x71A, x, y, s, nz p (m 0x71A)⟩, m) := by
  have h0 : prg 0x2FDA = 0xAD := by simpa using hb (0xAFDA, 0xAD) (by simp [codeAt])
  have h1 : prg 0x2FDB = 0x1A := by simpa using hb (0xAFDB, 0x1A) (by simp [codeAt])
  have h2 : prg 0x2FDC = 7 := by simpa using hb (0xAFDC, 7) (by simp [codeAt])
  ins [h0, h1, h2, b1C, b3F, b1A]

theorem i5 : nxt prg ⟨0xAFDD, a, x, y, s, p⟩ m = some (⟨0xAFDF, (aluFn 3 a 0 p).1, x, y, s, (aluFn 3 a 0 p).2⟩, m) := by
  have h0 : prg 0x2FDD = 0x69 := by simpa using hb (0xAFDD, 0x69) (by simp [codeAt])
  have h1 : prg 0x2FDE = 0 := by simpa using hb (0xAFDE, 0) (by simp [codeAt])
  ins [h0, h1]

theorem i6 : nxt prg ⟨0xAFDF, a, x, y, s, p⟩ m = some (⟨0xAFE2, a, x, y, s, p⟩, upd m 0x71A a) := by
  have h0 : prg 0x2FDF = 0x8D := by simpa using hb (0xAFDF, 0x8D) (by simp [codeAt])
  have h1 : prg 0x2FE0 = 0x1A := by simpa using hb (0xAFE0, 0x1A) (by simp [codeAt])
  have h2 : prg 0x2FE1 = 7 := by simpa using hb (0xAFE1, 7) (by simp [codeAt])
  ins [h0, h1, h2, b1C, b3F, b1A]

end

theorem add_low (a m p : UInt8) : (aluFn 3 a m (p &&& ~~~1)).1 = a + m := by
  simp only [aluFn, CPU.FC, CPU.FV]
  bv_decide

theorem add_carry (a m p : UInt8) :
    (aluFn 3 a m (p &&& ~~~1)).2 &&& 1 = if a.toNat + m.toNat < 256 then 0 else 1 := by
  have k : (aluFn 3 a m (p &&& ~~~1)).2 &&& 1 = if a.toUInt16 + m.toUInt16 > 0xFF then 1 else 0 := by
    simp only [aluFn, nz_c, CPU.FC, CPU.FV]
    bv_decide
  have e : a.toUInt16 + m.toUInt16 > 0xFF ↔ ¬ a.toNat + m.toNat < 256 := by
    have := a.toNat_lt
    have := m.toNat_lt
    rw [gt_iff_lt, UInt16.lt_iff_toNat_lt, UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16,
      Nat.mod_eq_of_lt (by omega)]
    show 255 < _ ↔ _
    omega
  rw [k]
  by_cases h : a.toNat + m.toNat < 256
  · rw [ite_eq_right (fun g => e.1 g h), ite_eq_left h]
  · rw [ite_eq_left (e.2 h), ite_eq_right h]

theorem add_high (h p : UInt8) : (aluFn 3 h 0 p).1 = h + (p &&& 1) := by
  simp only [aluFn, CPU.FC, CPU.FV]
  bv_decide

theorem nz_3C (p v : UInt8) : nz p v &&& 0x3C = p &&& 0x3C := by
  simp only [nz, CPU.FN, CPU.FZ]; split <;> bv_decide

theorem clr_3C (p : UInt8) : (p &&& ~~~(1 : UInt8)) &&& 0x3C = p &&& 0x3C := by bv_decide

theorem add_3C (a m p : UInt8) : (aluFn 3 a m p).2 &&& 0x3C = p &&& 0x3C := by
  simp only [aluFn, nz_3C, CPU.FC, CPU.FV]
  bv_decide

/-- The cells the instructions write. -/
def moved : List UInt16 := [0x71A, 0x71C, 0x73F, 0x73D]

/-- The screen's position, in pixels. -/
def screen (r : Ram) : Nat := 256 * (r 0x71A).toNat + (r 0x71C).toNat

/-- What they do: the position and the count go up by the same amount. -/
def Scrolled (r r' : Ram) : Prop :=
  ∃ u : UInt8, u ≤ 3 ∧ screen r' = (screen r + u.toNat) % 65536 ∧ r' 0x73D = r 0x73D + u ∧ ∀ i, i ∉ moved → r' i = r i

/-- They move the screen by A. The position has two bytes. -/
theorem screen_after (a : UInt8) (m : Ram) : screen (after a m) = (screen m + a.toNat) % 65536 := by
  have h1 : (after a m) 0x71A = m 0x71A + (if a.toNat + (m 0x71C).toNat < 256 then 0 else 1) := upd_same _ _ _
  have h2 : (after a m) 0x71C = a + m 0x71C := by
    simp only [after]; rw [upd_other _ _ _ _ (by decide), upd_other _ _ _ _ (by decide), upd_same]
  have := a.toNat_lt
  have := (m 0x71C).toNat_lt
  have := (m 0x71A).toNat_lt
  simp only [screen, h1, h2]
  split <;> simp only [UInt8.toNat_add, UInt8.toNat_ofNat] <;> omega

theorem after_other (a : UInt8) (m : Ram) {i : UInt16} (h1 : i ≠ 0x71C) (h2 : i ≠ 0x73F) (h3 : i ≠ 0x71A) :
    after a m i = m i := by
  simp only [after]; rw [upd_other _ _ _ _ h3, upd_other _ _ _ _ h2, upd_other _ _ _ _ h1]

theorem scrolled (u : UInt8) (m : Ram) (hu : u ≤ 3) : Scrolled m (after u (upd m 0x73D (u + m 0x73D))) := by
  refine ⟨u, hu, ?_, ?_, fun i hi => ?_⟩
  · rw [screen_after]
    unfold screen; rw [upd_other _ _ _ _ (by decide), upd_other _ _ _ _ (by decide)]
  · rw [after_other _ _ (by decide) (by decide) (by decide), upd_same, UInt8.add_comm]
  · simp only [moved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    rw [after_other _ _ hi.2.1 hi.2.2.1 hi.1, upd_other _ _ _ _ hi.2.2.2]

def pcs : List UInt16 := [0xAFC8, 0xAFC9, 0xAFCC, 0xAFCF, 0xAFD0, 0xAFD1, 0xAFD4, 0xAFD7, 0xAFDA, 0xAFDD, 0xAFDF]

/-- **The instructions from `$AFC8` to `$AFE2`.** -/
theorem eleven {S : Spec} {V : List UInt16} {c : Plan.Core} {s : UInt8} (h : At 0xAFC8 s c)
    (hV : ∀ a ∈ pcs, a ∉ V) (hy : c.p.regs.y = c.p.regs.a) (h3 : c.p.regs.a ≤ 3)
    (quiet : ∀ m : Ram, (∀ a, a ∉ moved → m a = c.p.ram a) → S.out m = false) :
    Thru S V c fun c' => ∃ a p m, Is c.p.prg ⟨0xAFE2, a, c.p.regs.x, c.p.regs.y, s, p⟩ m c' ∧
      p &&& 4 ≠ 0 ∧ p &&& 0x3C = c.p.regs.p &&& 0x3C ∧ Scrolled c.p.ram m := by
  have hb := bytes h.code
  obtain ⟨hpc, -, hbad, hi, hn, hs⟩ := h
  generalize hr : c.p.regs = r at *
  obtain ⟨pc, a, x, y, s', p⟩ := r
  simp only at hpc hi hs hy h3 ⊢
  subst hpc hs hy
  have q0 := quiet c.p.ram fun _ _ => rfl
  have cl (p : UInt8) (hi : p &&& 4 ≠ 0) : (p &&& ~~~(1 : UInt8)) &&& 4 ≠ 0 := by
    rw [show (p &&& ~~~(1 : UInt8)) &&& 4 = p &&& 4 by bv_decide]; exact hi
  have nv {r : Regs} (a : UInt16) (h : a ∈ pcs) (e : r.pc = a) : r.pc ≠ 0x8178 ∧ r.pc ≠ Plan.idlePC ∧ r.pc ∉ V := by
    have k : ∀ a ∈ pcs, a ≠ 0x8178 ∧ a ≠ Plan.idlePC := by decide
    rw [e]; exact ⟨(k a h).1, (k a h).2, hV a h⟩
  have q1 (v) : S.out (upd c.p.ram 0x73D v) = false :=
    quiet _ fun i hi => upd_other _ _ _ _ (by rintro rfl; exact hi (by decide))
  have q2 (v w) : S.out (upd (upd c.p.ram 0x73D v) 0x71C w) = false := quiet _ fun i hi => by
    rw [upd_other _ _ _ _ (by rintro rfl; exact hi (by decide)), upd_other _ _ _ _ (by rintro rfl; exact hi (by decide))]
  have q3 (v w z) : S.out (upd (upd (upd c.p.ram 0x73D v) 0x71C w) 0x73F z) = false := quiet _ fun i hi => by
    rw [upd_other _ _ _ _ (by rintro rfl; exact hi (by decide)), upd_other _ _ _ _ (by rintro rfl; exact hi (by decide)),
      upd_other _ _ _ _ (by rintro rfl; exact hi (by decide))]
  have f1 := cl p hi
  refine one (j0 hb y x y s' p _ hi) q0 (nv 0xAFC8 (by decide) rfl) ?_ c ⟨hr, rfl, rfl, hbad, hn⟩
  refine one (j1 hb _ x y s' _ _ f1) q0 (nv 0xAFC9 (by decide) rfl) ?_
  rw [add_low]
  obtain ⟨p1, hp1⟩ : ∃ p1, (aluFn 3 y (c.p.ram 0x73D) (p &&& ~~~1)).2 = p1 := ⟨_, rfl⟩
  rw [hp1]
  have f2 : p1 &&& 4 ≠ 0 := by rw [← hp1, alu_4]; exact f1
  have g2 : p1 &&& 0x3C = p &&& 0x3C := by rw [← hp1, add_3C, clr_3C]
  refine one (j2 hb _ x y s' _ _ f2) q0 (nv 0xAFCC (by decide) rfl) ?_
  refine one (j3 hb _ x y s' _ _ f2) (q1 _) (nv 0xAFCF (by decide) rfl) ?_
  have f3 : nz p1 y &&& 4 ≠ 0 := by rw [nz_4]; exact f2
  have f4 := cl _ f3
  refine one (i0 hb y x y s' _ _ f3) (q1 _) (nv 0xAFD0 (by decide) rfl) ?_
  refine one (i1 hb _ x y s' _ _ f4) (q1 _) (nv 0xAFD1 (by decide) rfl) ?_
  refine one (i2 hb _ x y s' _ _ (by rw [alu_4]; exact f4)) (q1 _) (nv 0xAFD4 (by decide) rfl) ?_
  refine one (i3 hb _ x y s' _ _ (by rw [alu_4]; exact f4)) (q2 _ _) (nv 0xAFD7 (by decide) rfl) ?_
  refine one (i4 hb _ x y s' _ _ (by rw [alu_4]; exact f4)) (q3 _ _ _) (nv 0xAFDA (by decide) rfl) ?_
  refine one (i5 hb _ x y s' _ _ (by rw [nz_4, alu_4]; exact f4)) (q3 _ _ _) (nv 0xAFDD (by decide) rfl) ?_
  refine one (i6 hb _ x y s' _ _ (by rw [alu_4, nz_4, alu_4]; exact f4)) (q3 _ _ _) (nv 0xAFDF (by decide) rfl) ?_
  intro c' hc'
  have key := scrolled y c.p.ram h3
  refine Thru.done hc'.bad ?_ ⟨_, _, _, ⟨hc'.regs, ?_, hc'.prg, hc'.bad, hc'.nmi⟩, ?_, ?_, key⟩
  · rw [hc'.ram]
    exact quiet _ fun i hi => by
      rw [upd_other _ _ _ _ (by rintro rfl; exact hi (by decide)), upd_other _ _ _ _ (by rintro rfl; exact hi (by decide)),
        upd_other _ _ _ _ (by rintro rfl; exact hi (by decide)), upd_other _ _ _ _ (by rintro rfl; exact hi (by decide))]
  · rw [hc'.ram, add_high, nz_c, add_low, add_carry, upd_other _ _ 0x71A _ (by decide), upd_other _ _ 0x71A _ (by decide)]
    rfl
  · rw [alu_4, nz_4, alu_4]; exact f4
  · rw [add_3C, nz_3C, add_3C, clr_3C, nz_3C, g2]

#print axioms eleven
end Smb.Level.Scroll
