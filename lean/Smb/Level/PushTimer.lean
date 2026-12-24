import Smb.Level.Push

/-!
# `ImpedePlayerMove`, with the timer `$785`

`Push.push` does not say what becomes of `$785`. `Shoved`: the routine either changes nothing, or it stops him, pushes him by a pixel and sets `$785` to `$10`, by which the scroll handler
leaves the screen alone. `shove` has the proof of `Push.push` with this one cell more; `Shoved.pushed` gives `Pushed` back.
-/
namespace Smb.Level.Push
open Smb Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Sim Smb.Sim.Reader Scroll Ins

/-- What it does. -/
def Shoved (r r' : Ram) : Prop :=
  (∀ i, i ∉ pushed → r' i = r i) ∧
    (r' = r ∨ r' 0x57 = 0 ∧ r' 0x785 = 0x10 ∧ (r 0x57 &&& 0x80 = 0 ∧ px r' = (px r + 65535) % 65536 ∨ (r 0x57 - 1) &&& 0x80 ≠ 0 ∧ px r' = (px r + 1) % 65536))

theorem Shoved.pushed {r r' : Ram} (h : Shoved r r') : Pushed r r' :=
  ⟨h.1, h.2.imp (fun e => by subst e; exact ⟨rfl, rfl, rfl⟩) fun h => ⟨h.1, h.2.2⟩⟩

section
variable {S : Spec} {V : List UInt16} {prg : Ram} {r : Ram} {s : UInt8}

/-- The end: the state at `$DF81`, with the flags that no instruction here changes. -/
def Ends (prg : Ram) (r : Ram) (s p0 : UInt8) (c' : Plan.Core) : Prop :=
  ∃ a x y p m, Is prg ⟨0xDF81, a, x, y, s, p⟩ m c' ∧ p &&& 0x3C = 0x24 ∧ p0 &&& 0x3C = 0x24 ∧ Shoved r m

/-- From `$DF66`, with A = `$FF` or 1. -/
theorem shove_tail (B : ∀ {a : UInt16} {v : UInt8}, code.contains (a, v) = true → prg (a &&& 0x7FFF) = v) (hV : ∀ a ∈ pcs, a ∉ V)
    (quiet : ∀ m : Ram, (∀ a, a ∉ pushed → m a = r a) → S.out m = false) {p0 : UInt8} (hp0 : p0 &&& 0x3C = 0x24) {a x y p : UInt8}
    (hp : p &&& 0x3C = 0x24) (ha : a = 0xFF ∧ r 0x57 &&& 0x80 = 0 ∨ a = 1 ∧ (r 0x57 - 1) &&& 0x80 ≠ 0) :
    ∀ c, Is prg ⟨0xDF66, a, x, y, s, p⟩ r c → Thru S V c (Ends prg r s p0) := by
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
  have m785 : m 0x785 = 0x10 := by rw [← hm]; exact (upd_other _ _ _ _ (by decide)).trans (upd_same _ _ _)
  have m86 : m 0x86 = r 0x86 := by rw [← hm]; exact (upd_other _ _ _ _ (by decide)).trans (upd_other _ _ _ _ (by decide))
  have m6D : m 0x6D = r 0x6D := by rw [← hm]; exact (upd_other _ _ _ _ (by decide)).trans (upd_other _ _ _ _ (by decide))
  -- from `$DF74`, with the sign byte in Y
  have last : ∀ {y p : UInt8}, p &&& 0x3C = 0x24 → (a = 0xFF ∧ y = 0xFF ∨ a = 1 ∧ y = 0) →
      ∀ c, Is prg ⟨0xDF74, a, x, y, s, p⟩ m c → Thru S V c (Ends prg r s p0) := by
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
    refine Thru.done I.bad (by rw [I.ram]; exact quiet _ u5) ⟨_, _, _, _, _, ⟨I.regs, I.ram, I.prg, I.bad, I.nmi⟩, g5, hp0, u5, .inr ⟨?_, ?_, ?_⟩⟩
    · exact (upd_other _ _ _ _ (by decide)).trans ((upd_other _ _ _ _ (by decide)).trans ((upd_other _ _ _ _ (by decide)).trans m57))
    · exact (upd_other _ _ _ _ (by decide)).trans ((upd_other _ _ _ _ (by decide)).trans ((upd_other _ _ _ _ (by decide)).trans m785))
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

/-- **`ImpedePlayerMove`, with `$785`.** -/
theorem shove {c : Plan.Core} (h : At 0xDF4B s c) (hf : c.p.regs.p &&& 0x3C = 0x24) (hV : ∀ a ∈ pcs, a ∉ V)
    (quiet : ∀ m : Ram, (∀ a, a ∉ pushed → m a = c.p.ram a) → S.out m = false) :
    Thru S V c (Ends c.p.prg c.p.ram s c.p.regs.p) := by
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
  have T := fun {a x y p : UInt8} => shove_tail (S := S) (V := V) (s := s) B hV quiet hf (a := a) (x := x) (y := y) (p := p)
  revert is0
  generalize c.p.regs.a = a0
  generalize c.p.regs.x = x0
  generalize c.p.regs.y = y0
  generalize c.p.regs.p = p0 at hf T ⊢
  intro is0
  have stay : ∀ {a x y p : UInt8}, p &&& 0x3C = 0x24 → ∀ c', Is c.p.prg ⟨0xDF81, a, x, y, s, p⟩ c.p.ram c' →
      Thru S V c' (Ends c.p.prg c.p.ram s p0) := fun hp c' I =>
    Thru.done I.bad (by rw [I.ram]; exact q0) ⟨_, _, _, _, _, I, hp, hf, fun _ _ => rfl, .inl rfl⟩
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

#print axioms shove
end Smb.Level.Push
