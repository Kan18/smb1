import Smb.Level.Ins

/-!
# `ImpedePlayerMove`: out of the wall by a pixel

`$DF4B` to `$DF81`. With 1 in `$00` the wall is on the right: Mario goes a pixel left if he is not moving left. With
anything else he goes a pixel right if he is not moving right. Either way he is stopped.
-/
namespace Smb.Level.Push
open Smb Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Sim Smb.Sim.Reader Scroll Ins

/-- Mario's position in pixels. -/
def px (r : Ram) : Nat := 256 * (r 0x6D).toNat + (r 0x86).toNat

/-- The cells the routine writes. -/
def pushed : List UInt16 := [0, 0x57, 0x6D, 0x86, 0x785]

/-- What it does. -/
def Pushed (r r' : Ram) : Prop :=
  (∀ i, i ∉ pushed → r' i = r i) ∧
    (r' 0x57 = r 0x57 ∧ r' 0x6D = r 0x6D ∧ r' 0x86 = r 0x86 ∨
      r' 0x57 = 0 ∧ (r 0x57 &&& 0x80 = 0 ∧ px r' = (px r + 65535) % 65536 ∨
        (r 0x57 - 1) &&& 0x80 ≠ 0 ∧ px r' = (px r + 1) % 65536))

def code : List (UInt16 × UInt8) :=
  [(0xDF4B, 0xA9), (0xDF4C, 0), (0xDF4D, 0xA4), (0xDF4E, 0x57), (0xDF4F, 0xA6), (0xDF50, 0), (0xDF51, 0xCA), (0xDF52, 0xD0),
   (0xDF53, 0x0A), (0xDF54, 0xE8), (0xDF55, 0xC0), (0xDF56, 0), (0xDF57, 0x30), (0xDF58, 0x28), (0xDF59, 0xA9), (0xDF5A, 0xFF),
   (0xDF5B, 0x4C), (0xDF5C, 0x66), (0xDF5D, 0xDF), (0xDF5E, 0xA2), (0xDF5F, 2), (0xDF60, 0xC0), (0xDF61, 1), (0xDF62, 0x10),
   (0xDF63, 0x1D), (0xDF64, 0xA9), (0xDF65, 1), (0xDF66, 0xA0), (0xDF67, 0x10), (0xDF68, 0x8C), (0xDF69, 0x85), (0xDF6A, 7),
   (0xDF6B, 0xA0), (0xDF6C, 0), (0xDF6D, 0x84), (0xDF6E, 0x57), (0xDF6F, 0xC9), (0xDF70, 0), (0xDF71, 0x10), (0xDF72, 1),
   (0xDF73, 0x88), (0xDF74, 0x84), (0xDF75, 0), (0xDF76, 0x18), (0xDF77, 0x65), (0xDF78, 0x86), (0xDF79, 0x85), (0xDF7A, 0x86),
   (0xDF7B, 0xA5), (0xDF7C, 0x6D), (0xDF7D, 0x65), (0xDF7E, 0), (0xDF7F, 0x85), (0xDF80, 0x6D)]

theorem rom_code : code.all (fun q => romB q.1 == q.2 && decide (0x8000 ≤ q.1)) = true := by native_decide

theorem byte {s : Plain} (hc : Code romB s) {a : UInt16} {v : UInt8} (h : code.contains (a, v) = true) :
    s.prg (a &&& 0x7FFF) = v := by
  have k := List.all_eq_true.1 rom_code _ (by simpa using h)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  exact (hc _ k.2).trans k.1

theorem add_val (h k p : UInt8) : (aluFn 3 h k p).1 = h + k + (p &&& 1) := by
  simp only [aluFn, CPU.FC, CPU.FV]
  bv_decide

/-- The addresses where the routine's instructions start. -/
def pcs : List UInt16 := [0xDF4B, 0xDF4D, 0xDF4F, 0xDF51, 0xDF52, 0xDF54, 0xDF55, 0xDF57, 0xDF59, 0xDF5B, 0xDF5E, 0xDF60, 0xDF62,
  0xDF64, 0xDF66, 0xDF68, 0xDF6B, 0xDF6D, 0xDF6F, 0xDF71, 0xDF73, 0xDF74, 0xDF76, 0xDF77, 0xDF79, 0xDF7B, 0xDF7D, 0xDF7F]

theorem pcs_ok {V : List UInt16} (hV : ∀ a ∈ pcs, a ∉ V) {r : Regs} (a : UInt16) (h : a ∈ pcs) (e : r.pc = a) :
    r.pc ≠ 0x8178 ∧ r.pc ≠ Plan.idlePC ∧ r.pc ∉ V := by
  have k : ∀ a ∈ pcs, a ≠ 0x8178 ∧ a ≠ Plan.idlePC := by decide
  rw [e]; exact ⟨(k a h).1, (k a h).2, hV a h⟩

theorem rom {a : UInt16} (h : a ∈ pcs) : Rom a := by
  have k : ∀ a ∈ pcs, 0x8000 ≤ a ∧ a ≤ 0xFFF0 ∧ a ≠ 0x90CC := by decide
  exact ⟨(k a h).1, (k a h).2.1, (k a h).2.2⟩

theorem carry_left (lo hi : UInt8) : 256 * (hi + 0xFF + (if (0xFF : UInt8).toNat + lo.toNat < 256 then 0 else 1)).toNat +
    (0xFF + lo).toNat = (256 * hi.toNat + lo.toNat + 65535) % 65536 := by
  have := lo.toNat_lt
  have := hi.toNat_lt
  split <;> simp only [UInt8.toNat_add, UInt8.toNat_ofNat] at * <;> omega

theorem carry_right (lo hi : UInt8) : 256 * (hi + 0 + (if (1 : UInt8).toNat + lo.toNat < 256 then 0 else 1)).toNat +
    (1 + lo).toNat = (256 * hi.toNat + lo.toNat + 1) % 65536 := by
  have := lo.toNat_lt
  have := hi.toNat_lt
  split <;> simp only [UInt8.toNat_add, UInt8.toNat_ofNat] at * <;> omega

section
variable {S : Spec} {V : List UInt16} {prg : Ram} {r : Ram} {s : UInt8}

/-- The end: the state at `$DF81`, with the flags that no instruction here changes. -/
def End (prg : Ram) (r : Ram) (s p0 : UInt8) (c' : Plan.Core) : Prop :=
  ∃ a x y p m, Is prg ⟨0xDF81, a, x, y, s, p⟩ m c' ∧ p &&& 0x3C = 0x24 ∧ p0 &&& 0x3C = 0x24 ∧ Pushed r m

/-- From `$DF66`, with A = `$FF` or 1. -/
theorem tail (B : ∀ {a : UInt16} {v : UInt8}, code.contains (a, v) = true → prg (a &&& 0x7FFF) = v) (hV : ∀ a ∈ pcs, a ∉ V)
    (quiet : ∀ m : Ram, (∀ a, a ∉ pushed → m a = r a) → S.out m = false) {p0 : UInt8} (hp0 : p0 &&& 0x3C = 0x24) {a x y p : UInt8}
    (hp : p &&& 0x3C = 0x24) (ha : a = 0xFF ∧ r 0x57 &&& 0x80 = 0 ∨ a = 1 ∧ (r 0x57 - 1) &&& 0x80 ≠ 0) :
    ∀ c, Is prg ⟨0xDF66, a, x, y, s, p⟩ r c → Thru S V c (End prg r s p0) := by
  have ok {r : Regs} (a : UInt16) (h : a ∈ pcs) (e : r.pc = a) := pcs_ok hV a h e
  have out {m : Ram} {a : UInt16} {v : UInt8} (ha : a ∈ pushed) (h : ∀ i, i ∉ pushed → m i = r i) : ∀ i, i ∉ pushed → upd m a v i = r i :=
    fun i hi => (upd_other _ _ _ _ (by rintro rfl; exact hi ha)).trans (h i hi)
  have u0 : ∀ i, i ∉ pushed → r i = r i := fun _ _ => rfl
  refine one (ldy_imm (b := 0x10) (n := 0xDF68) (rom (by decide)) (irq hp) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u0) (ok 0xDF66 (by decide) rfl) ?_
  have f1 := (nz_3C p 0x10).trans hp
  refine one (sty_abs (b := 0x85) (c := 7) (n := 0xDF6B) (rom (by decide)) (irq f1) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide)) (quiet _ u0) (ok 0xDF68 (by decide) rfl) ?_
  rw [show base 0x85 7 = 0x785 by decide]
  have u1 := out (v := 0x10) (a := 0x785) (by decide) u0
  refine one (ldy_imm (b := 0) (n := 0xDF6D) (rom (by decide)) (irq f1) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u1) (ok 0xDF6B (by decide) rfl) ?_
  have f2 := (nz_3C (nz p 0x10) 0).trans f1
  refine one (sty_zp (b := 0x57) (n := 0xDF6F) (rom (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u1) (ok 0xDF6D (by decide) rfl) ?_
  rw [show (0x57 : UInt8).toUInt16 = 0x57 by decide]
  have u2 := out (v := 0) (a := 0x57) (by decide) u1
  refine one (cmp_imm (b := 0) (n := 0xDF71) (rom (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u2) (ok 0xDF6F (by decide) rfl) ?_
  have f3 := (cmp_3C a 0 _).trans f2
  refine one (bpl (b := 1) (n := 0xDF73) (t := 0xDF74) (rom (by decide)) (irq f3) (B (by decide)) (B (by decide)) (by decide) (by decide) (by decide)) (quiet _ u2) (ok 0xDF71 (by decide) rfl) ?_
  generalize hm : upd (upd r 0x785 0x10) 0x57 0 = m at u2 ⊢
  have m57 : m 0x57 = 0 := by rw [← hm]; exact upd_same _ _ _
  have m86 : m 0x86 = r 0x86 := by rw [← hm]; exact (upd_other _ _ _ _ (by decide)).trans (upd_other _ _ _ _ (by decide))
  have m6D : m 0x6D = r 0x6D := by rw [← hm]; exact (upd_other _ _ _ _ (by decide)).trans (upd_other _ _ _ _ (by decide))
  -- from `$DF74`, with the sign byte in Y
  have last : ∀ {y p : UInt8}, p &&& 0x3C = 0x24 → (a = 0xFF ∧ y = 0xFF ∨ a = 1 ∧ y = 0) →
      ∀ c, Is prg ⟨0xDF74, a, x, y, s, p⟩ m c → Thru S V c (End prg r s p0) := by
    intro y p g1 hy
    refine one (sty_zp (b := 0) (n := 0xDF76) (rom (by decide)) (irq g1) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u2) (ok 0xDF74 (by decide) rfl) ?_
    rw [show (0 : UInt8).toUInt16 = 0 by decide]
    have u3 := out (v := y) (a := 0) (by decide) u2
    refine one (clc (n := 0xDF77) (rom (by decide)) (irq g1) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xDF76 (by decide) rfl) ?_
    have g2 := (clr_3C p).trans g1
    refine one (adc_zp (b := 0x86) (n := 0xDF79) (rom (by decide)) (irq g2) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xDF77 (by decide) rfl) ?_
    rw [show (0x86 : UInt8).toUInt16 = 0x86 by decide, add_low, show upd m 0 y 0x86 = r 0x86 from (upd_other _ _ _ _ (by decide)).trans m86]
    have cy := add_carry a (r 0x86) p
    have g3 := (add_3C a (r 0x86) _).trans g2
    refine one (sta_zp (b := 0x86) (n := 0xDF7B) (rom (by decide)) (irq g3) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xDF79 (by decide) rfl) ?_
    rw [show (0x86 : UInt8).toUInt16 = 0x86 by decide]
    have u4 := out (v := a + r 0x86) (a := 0x86) (by decide) u3
    refine one (lda_zp (b := 0x6D) (n := 0xDF7D) (rom (by decide)) (irq g3) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u4) (ok 0xDF7B (by decide) rfl) ?_
    rw [show (0x6D : UInt8).toUInt16 = 0x6D by decide, show upd (upd m 0 y) 0x86 (a + r 0x86) 0x6D = r 0x6D from
      (upd_other _ _ _ _ (by decide)).trans ((upd_other _ _ _ _ (by decide)).trans m6D)]
    have g4 := (nz_3C (aluFn 3 a (r 0x86) (p &&& ~~~1)).2 (r 0x6D)).trans g3
    refine one (adc_zp (b := 0) (n := 0xDF7F) (rom (by decide)) (irq g4) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u4) (ok 0xDF7D (by decide) rfl) ?_
    rw [show (0 : UInt8).toUInt16 = 0 by decide, show upd (upd m 0 y) 0x86 (a + r 0x86) 0 = y from
      (upd_other _ _ _ _ (by decide)).trans (upd_same _ _ _), add_val, nz_c, cy]
    have g5 := (add_3C (r 0x6D) y _).trans g4
    refine one (sta_zp (b := 0x6D) (n := 0xDF81) (rom (by decide)) (irq g5) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u4) (ok 0xDF7F (by decide) rfl) ?_
    rw [show (0x6D : UInt8).toUInt16 = 0x6D by decide]
    have u5 := out (v := r 0x6D + y + (if a.toNat + (r 0x86).toNat < 256 then 0 else 1)) (a := 0x6D) (by decide) u4
    intro c' I
    refine Thru.done I.bad (by rw [I.ram]; exact quiet _ u5) ⟨_, _, _, _, _, ⟨I.regs, I.ram, I.prg, I.bad, I.nmi⟩, g5, hp0, u5, .inr ⟨?_, ?_⟩⟩
    · exact (upd_other _ _ _ _ (by decide)).trans ((upd_other _ _ _ _ (by decide)).trans ((upd_other _ _ _ _ (by decide)).trans m57))
    · have e6 : ∀ v w, upd (upd (upd m 0 y) 0x86 v) 0x6D w 0x6D = w := fun _ _ => upd_same _ _ _
      have e8 : ∀ v w, upd (upd (upd m 0 y) 0x86 v) 0x6D w 0x86 = v := fun _ _ =>
        (upd_other _ _ _ _ (by decide)).trans (upd_same _ _ _)
      simp only [px, e6, e8]
      rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ha with h | h
        · exact .inl ⟨h.2, carry_left _ _⟩
        · exact absurd h.1 (by decide)
      · rcases ha with h | h
        · exact absurd h.1 (by decide)
        · exact .inr ⟨h.2, carry_right _ _⟩
  rw [cmp_n]
  rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rw [if_neg (by decide)]
    refine one (dey (n := 0xDF74) (rom (by decide)) (irq f3) (B (by decide)) (by decide)) (quiet _ u2) (ok 0xDF73 (by decide) rfl) ?_
    exact last ((nz_3C _ _).trans f3) (.inl ⟨rfl, by decide⟩)
  · rw [if_pos (by decide)]
    exact last f3 (.inr ⟨rfl, rfl⟩)

/-- **`ImpedePlayerMove`.** -/
theorem push {c : Plan.Core} (h : At 0xDF4B s c) (hf : c.p.regs.p &&& 0x3C = 0x24) (hV : ∀ a ∈ pcs, a ∉ V)
    (quiet : ∀ m : Ram, (∀ a, a ∉ pushed → m a = c.p.ram a) → S.out m = false) :
    Thru S V c (End c.p.prg c.p.ram s c.p.regs.p) := by
  have B {a v} (h' : code.contains (a, v) = true) := byte h.code (a := a) (v := v) h'
  have ok {r : Regs} (a : UInt16) (h : a ∈ pcs) (e : r.pc = a) := pcs_ok hV a h e
  have q0 := quiet c.p.ram fun _ _ => rfl
  have is0 : Is c.p.prg ⟨0xDF4B, c.p.regs.a, c.p.regs.x, c.p.regs.y, s, c.p.regs.p⟩ c.p.ram c := by
    refine ⟨?_, rfl, rfl, h.bad, h.nmiOff⟩
    have e1 := h.pc
    have e2 := h.sp
    generalize c.p.regs = g at e1 e2
    obtain ⟨_, _, _, _, _, _⟩ := g
    simp only at e1 e2; subst e1 e2; rfl
  have T := fun {a x y p : UInt8} => tail (S := S) (V := V) (s := s) B hV quiet hf (a := a) (x := x) (y := y) (p := p)
  revert is0
  generalize c.p.regs.a = a0
  generalize c.p.regs.x = x0
  generalize c.p.regs.y = y0
  generalize c.p.regs.p = p0 at hf T ⊢
  intro is0
  have stay : ∀ {a x y p : UInt8}, p &&& 0x3C = 0x24 → ∀ c', Is c.p.prg ⟨0xDF81, a, x, y, s, p⟩ c.p.ram c' →
      Thru S V c' (End c.p.prg c.p.ram s p0) := fun hp c' I =>
    Thru.done I.bad (by rw [I.ram]; exact q0) ⟨_, _, _, _, _, I, hp, hf, fun _ _ => rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  refine one (lda_imm (b := 0) (n := 0xDF4D) (rom (by decide)) (irq hf) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF4B (by decide) rfl) ?_ c is0
  have f1 := (nz_3C p0 0).trans hf
  refine one (ldy_zp (b := 0x57) (n := 0xDF4F) (rom (by decide)) (irq f1) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF4D (by decide) rfl) ?_
  rw [show (0x57 : UInt8).toUInt16 = 0x57 by decide]
  have f2 := (nz_3C (nz p0 0) (c.p.ram 0x57)).trans f1
  refine one (ldx_zp (b := 0) (n := 0xDF51) (rom (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF4F (by decide) rfl) ?_
  have f3 := (nz_3C (nz (nz p0 0) (c.p.ram 0x57)) (c.p.ram (0 : UInt8).toUInt16)).trans f2
  refine one (dex (n := 0xDF52) (rom (by decide)) (irq f3) (B (by decide)) (by decide)) q0 (ok 0xDF51 (by decide) rfl) ?_
  have f4 := (nz_3C _ (c.p.ram (0 : UInt8).toUInt16 - 1)).trans f3
  refine one (bne (b := 0x0A) (n := 0xDF54) (t := 0xDF5E) (rom (by decide)) (irq f4) (B (by decide)) (B (by decide)) (by decide) (by decide) (by decide)) q0 (ok 0xDF52 (by decide) rfl) ?_
  split
  · refine one (ldx_imm (b := 2) (n := 0xDF60) (rom (by decide)) (irq f4) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF5E (by decide) rfl) ?_
    have f5 := (nz_3C _ 2).trans f4
    refine one (cpy_imm (b := 1) (n := 0xDF62) (rom (by decide)) (irq f5) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF60 (by decide) rfl) ?_
    have f6 := (cmp_3C (c.p.ram 0x57) 1 _).trans f5
    refine one (bpl (b := 0x1D) (n := 0xDF64) (t := 0xDF81) (rom (by decide)) (irq f6) (B (by decide)) (B (by decide)) (by decide) (by decide) (by decide)) q0 (ok 0xDF62 (by decide) rfl) ?_
    rw [cmp_n]
    split
    · exact stay f6
    · rename_i hv
      refine one (lda_imm (b := 1) (n := 0xDF66) (rom (by decide)) (irq f6) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF64 (by decide) rfl) ?_
      exact T ((nz_3C _ 1).trans f6) (.inr ⟨rfl, hv⟩)
  · refine one (inx (n := 0xDF55) (rom (by decide)) (irq f4) (B (by decide)) (by decide)) q0 (ok 0xDF54 (by decide) rfl) ?_
    have f5 := (nz_3C _ (c.p.ram (0 : UInt8).toUInt16 - 1 + 1)).trans f4
    refine one (cpy_imm (b := 0) (n := 0xDF57) (rom (by decide)) (irq f5) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF55 (by decide) rfl) ?_
    have f6 := (cmp_3C (c.p.ram 0x57) 0 _).trans f5
    refine one (bmi (b := 0x28) (n := 0xDF59) (t := 0xDF81) (rom (by decide)) (irq f6) (B (by decide)) (B (by decide)) (by decide) (by decide) (by decide)) q0 (ok 0xDF57 (by decide) rfl) ?_
    rw [cmp_n]
    split
    · exact stay f6
    · rename_i hv
      refine one (lda_imm (b := 0xFF) (n := 0xDF5B) (rom (by decide)) (irq f6) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF59 (by decide) rfl) ?_
      have f7 := (nz_3C _ 0xFF).trans f6
      refine one (jmp (b := 0x66) (c := 0xDF) (n := 0xDF66) (rom (by decide)) (irq f7) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide)) q0 (ok 0xDF5B (by decide) rfl) ?_
      exact T f7 (.inl ⟨rfl, by simpa using hv⟩)
end

#print axioms push
end Smb.Level.Push
