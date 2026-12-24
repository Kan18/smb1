import Smb.Level.Push
import Smb.Level.Play.Stages

/-!
# The push at a wall, with the side it came from

`Push.push` with the side: a wall on the right (1 in `$00`) moves him a pixel left at most, one on the left a pixel right at most. `sideJoint` goes on to the `rts` at `$DF8A`, and
so has `$490` too: a wall on the right clears bit 0. The proof is that of `Push.push`, which could be replaced by this one. Nothing here is about one level.
-/
namespace Smb.Level.Bump
open Smb Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Sim Smb.Sim.Reader Ins
open Scroll (Is one nz_3C add_3C clr_3C add_carry add_low)
open Push (px pushed code byte add_val pcs pcs_ok carry_left carry_right)

/-- What it does, with X = 1 for a wall on the right and 2 for one on the left. -/
def Bumped (x : UInt8) (r r' : Ram) : Prop :=
  (∀ i, i ∉ pushed → r' i = r i) ∧ (x = 1 ∨ x = 2) ∧
    (r' 0x57 = r 0x57 ∧ r' 0x6D = r 0x6D ∧ r' 0x86 = r 0x86 ∨
      r' 0x57 = 0 ∧ (x = 1 ∧ r 0x57 &&& 0x80 = 0 ∧ px r' = (px r + 65535) % 65536 ∨
        x = 2 ∧ (r 0x57 - 1) &&& 0x80 ≠ 0 ∧ px r' = (px r + 1) % 65536))

section
variable {S : Spec} {V : List UInt16} {prg : Ram} {r : Ram} {s : UInt8}

def Side (prg : Ram) (r : Ram) (s : UInt8) (c' : Plan.Core) : Prop :=
  ∃ a x y p m, Is prg ⟨0xDF81, a, x, y, s, p⟩ m c' ∧ p &&& 0x3C = 0x24 ∧ Bumped x r m

/-- From `$DF66`, with A = `$FF` or 1. -/
theorem moved (B : ∀ {a : UInt16} {v : UInt8}, code.contains (a, v) = true → prg (a &&& 0x7FFF) = v) (hV : ∀ a ∈ pcs, a ∉ V)
    (quiet : ∀ m : Ram, (∀ a, a ∉ pushed → m a = r a) → S.out m = false) {a x y p : UInt8}
    (hp : p &&& 0x3C = 0x24) (ha : a = 0xFF ∧ x = 1 ∧ r 0x57 &&& 0x80 = 0 ∨ a = 1 ∧ x = 2 ∧ (r 0x57 - 1) &&& 0x80 ≠ 0) :
    ∀ c, Is prg ⟨0xDF66, a, x, y, s, p⟩ r c → Thru S V c (Side prg r s) := by
  have ok {r : Regs} (a : UInt16) (h : a ∈ pcs) (e : r.pc = a) := pcs_ok hV a h e
  have out {m : Ram} {a : UInt16} {v : UInt8} (ha : a ∈ pushed) (h : ∀ i, i ∉ pushed → m i = r i) : ∀ i, i ∉ pushed → upd m a v i = r i :=
    fun i hi => (upd_other _ _ _ _ (by rintro rfl; exact hi ha)).trans (h i hi)
  have u0 : ∀ i, i ∉ pushed → r i = r i := fun _ _ => rfl
  refine one (ldy_imm (b := 0x10) (n := 0xDF68) (Push.rom (by decide)) (irq hp) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u0) (ok 0xDF66 (by decide) rfl) ?_
  have f1 := (nz_3C p 0x10).trans hp
  refine one (sty_abs (b := 0x85) (c := 7) (n := 0xDF6B) (Push.rom (by decide)) (irq f1) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide)) (quiet _ u0) (ok 0xDF68 (by decide) rfl) ?_
  rw [show base 0x85 7 = 0x785 by decide]
  have u1 := out (v := 0x10) (a := 0x785) (by decide) u0
  refine one (ldy_imm (b := 0) (n := 0xDF6D) (Push.rom (by decide)) (irq f1) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u1) (ok 0xDF6B (by decide) rfl) ?_
  have f2 := (nz_3C (nz p 0x10) 0).trans f1
  refine one (sty_zp (b := 0x57) (n := 0xDF6F) (Push.rom (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u1) (ok 0xDF6D (by decide) rfl) ?_
  rw [show (0x57 : UInt8).toUInt16 = 0x57 by decide]
  have u2 := out (v := 0) (a := 0x57) (by decide) u1
  refine one (cmp_imm (b := 0) (n := 0xDF71) (Push.rom (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u2) (ok 0xDF6F (by decide) rfl) ?_
  have f3 := (cmp_3C a 0 _).trans f2
  refine one (bpl (b := 1) (n := 0xDF73) (t := 0xDF74) (Push.rom (by decide)) (irq f3) (B (by decide)) (B (by decide)) (by decide) (by decide) (by decide)) (quiet _ u2) (ok 0xDF71 (by decide) rfl) ?_
  generalize hm : upd (upd r 0x785 0x10) 0x57 0 = m at u2 ⊢
  have m57 : m 0x57 = 0 := by rw [← hm]; exact upd_same _ _ _
  have m86 : m 0x86 = r 0x86 := by rw [← hm]; exact (upd_other _ _ _ _ (by decide)).trans (upd_other _ _ _ _ (by decide))
  have m6D : m 0x6D = r 0x6D := by rw [← hm]; exact (upd_other _ _ _ _ (by decide)).trans (upd_other _ _ _ _ (by decide))
  -- from `$DF74`, with the sign byte in Y
  have last : ∀ {y p : UInt8}, p &&& 0x3C = 0x24 → (a = 0xFF ∧ y = 0xFF ∨ a = 1 ∧ y = 0) →
      ∀ c, Is prg ⟨0xDF74, a, x, y, s, p⟩ m c → Thru S V c (Side prg r s) := by
    intro y p g1 hy
    refine one (sty_zp (b := 0) (n := 0xDF76) (Push.rom (by decide)) (irq g1) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u2) (ok 0xDF74 (by decide) rfl) ?_
    rw [show (0 : UInt8).toUInt16 = 0 by decide]
    have u3 := out (v := y) (a := 0) (by decide) u2
    refine one (clc (n := 0xDF77) (Push.rom (by decide)) (irq g1) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xDF76 (by decide) rfl) ?_
    have g2 := (clr_3C p).trans g1
    refine one (adc_zp (b := 0x86) (n := 0xDF79) (Push.rom (by decide)) (irq g2) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xDF77 (by decide) rfl) ?_
    rw [show (0x86 : UInt8).toUInt16 = 0x86 by decide, add_low, show upd m 0 y 0x86 = r 0x86 from (upd_other _ _ _ _ (by decide)).trans m86]
    have cy := add_carry a (r 0x86) p
    have g3 := (add_3C a (r 0x86) _).trans g2
    refine one (sta_zp (b := 0x86) (n := 0xDF7B) (Push.rom (by decide)) (irq g3) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xDF79 (by decide) rfl) ?_
    rw [show (0x86 : UInt8).toUInt16 = 0x86 by decide]
    have u4 := out (v := a + r 0x86) (a := 0x86) (by decide) u3
    refine one (lda_zp (b := 0x6D) (n := 0xDF7D) (Push.rom (by decide)) (irq g3) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u4) (ok 0xDF7B (by decide) rfl) ?_
    rw [show (0x6D : UInt8).toUInt16 = 0x6D by decide, show upd (upd m 0 y) 0x86 (a + r 0x86) 0x6D = r 0x6D from
      (upd_other _ _ _ _ (by decide)).trans ((upd_other _ _ _ _ (by decide)).trans m6D)]
    have g4 := (nz_3C (aluFn 3 a (r 0x86) (p &&& ~~~1)).2 (r 0x6D)).trans g3
    refine one (adc_zp (b := 0) (n := 0xDF7F) (Push.rom (by decide)) (irq g4) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u4) (ok 0xDF7D (by decide) rfl) ?_
    rw [show (0 : UInt8).toUInt16 = 0 by decide, show upd (upd m 0 y) 0x86 (a + r 0x86) 0 = y from
      (upd_other _ _ _ _ (by decide)).trans (upd_same _ _ _), add_val, nz_c, cy]
    have g5 := (add_3C (r 0x6D) y _).trans g4
    refine one (sta_zp (b := 0x6D) (n := 0xDF81) (Push.rom (by decide)) (irq g5) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u4) (ok 0xDF7F (by decide) rfl) ?_
    rw [show (0x6D : UInt8).toUInt16 = 0x6D by decide]
    have u5 := out (v := r 0x6D + y + (if a.toNat + (r 0x86).toNat < 256 then 0 else 1)) (a := 0x6D) (by decide) u4
    intro c' I
    refine Thru.done I.bad (by rw [I.ram]; exact quiet _ u5) ⟨_, _, _, _, _, ⟨I.regs, I.ram, I.prg, I.bad, I.nmi⟩, g5, u5, ha.elim (fun h => .inl h.2.1) (fun h => .inr h.2.1), .inr ⟨?_, ?_⟩⟩
    · exact (upd_other _ _ _ _ (by decide)).trans ((upd_other _ _ _ _ (by decide)).trans ((upd_other _ _ _ _ (by decide)).trans m57))
    · have e6 : ∀ v w, upd (upd (upd m 0 y) 0x86 v) 0x6D w 0x6D = w := fun _ _ => upd_same _ _ _
      have e8 : ∀ v w, upd (upd (upd m 0 y) 0x86 v) 0x6D w 0x86 = v := fun _ _ =>
        (upd_other _ _ _ _ (by decide)).trans (upd_same _ _ _)
      simp only [px, e6, e8]
      rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ha with h | h
        · exact .inl ⟨h.2.1, h.2.2, carry_left _ _⟩
        · exact absurd h.1 (by decide)
      · rcases ha with h | h
        · exact absurd h.1 (by decide)
        · exact .inr ⟨h.2.1, h.2.2, carry_right _ _⟩
  rw [cmp_n]
  rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rw [ite_eq_right (by decide)]
    refine one (dey (n := 0xDF74) (Push.rom (by decide)) (irq f3) (B (by decide)) (by decide)) (quiet _ u2) (ok 0xDF73 (by decide) rfl) ?_
    exact last ((nz_3C _ _).trans f3) (.inl ⟨rfl, by decide⟩)
  · rw [ite_eq_left (by decide)]
    exact last f3 (.inr ⟨rfl, rfl⟩)

/-- **`ImpedePlayerMove`.** -/
theorem side {c : Plan.Core} (h : At 0xDF4B s c) (hf : c.p.regs.p &&& 0x3C = 0x24) (hV : ∀ a ∈ pcs, a ∉ V)
    (quiet : ∀ m : Ram, (∀ a, a ∉ pushed → m a = c.p.ram a) → S.out m = false) :
    Thru S V c (Side c.p.prg c.p.ram s) := by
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
  have T := fun {a x y p : UInt8} => moved (S := S) (V := V) (s := s) B hV quiet (a := a) (x := x) (y := y) (p := p)
  revert is0
  generalize c.p.regs.a = a0
  generalize c.p.regs.x = x0
  generalize c.p.regs.y = y0
  generalize c.p.regs.p = p0 at hf ⊢
  intro is0
  have stay : ∀ {a x y p : UInt8}, p &&& 0x3C = 0x24 → (x = 1 ∨ x = 2) → ∀ c', Is c.p.prg ⟨0xDF81, a, x, y, s, p⟩ c.p.ram c' →
      Thru S V c' (Side c.p.prg c.p.ram s) := fun hp hx c' I =>
    Thru.done I.bad (by rw [I.ram]; exact q0) ⟨_, _, _, _, _, I, hp, fun _ _ => rfl, hx, .inl ⟨rfl, rfl, rfl⟩⟩
  refine one (lda_imm (b := 0) (n := 0xDF4D) (Push.rom (by decide)) (irq hf) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF4B (by decide) rfl) ?_ c is0
  have f1 := (nz_3C p0 0).trans hf
  refine one (ldy_zp (b := 0x57) (n := 0xDF4F) (Push.rom (by decide)) (irq f1) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF4D (by decide) rfl) ?_
  rw [show (0x57 : UInt8).toUInt16 = 0x57 by decide]
  have f2 := (nz_3C (nz p0 0) (c.p.ram 0x57)).trans f1
  refine one (ldx_zp (b := 0) (n := 0xDF51) (Push.rom (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF4F (by decide) rfl) ?_
  have f3 := (nz_3C (nz (nz p0 0) (c.p.ram 0x57)) (c.p.ram (0 : UInt8).toUInt16)).trans f2
  refine one (dex (n := 0xDF52) (Push.rom (by decide)) (irq f3) (B (by decide)) (by decide)) q0 (ok 0xDF51 (by decide) rfl) ?_
  have f4 := (nz_3C _ (c.p.ram (0 : UInt8).toUInt16 - 1)).trans f3
  refine one (bne (b := 0x0A) (n := 0xDF54) (t := 0xDF5E) (Push.rom (by decide)) (irq f4) (B (by decide)) (B (by decide)) (by decide) (by decide) (by decide)) q0 (ok 0xDF52 (by decide) rfl) ?_
  split
  · refine one (ldx_imm (b := 2) (n := 0xDF60) (Push.rom (by decide)) (irq f4) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF5E (by decide) rfl) ?_
    have f5 := (nz_3C _ 2).trans f4
    refine one (cpy_imm (b := 1) (n := 0xDF62) (Push.rom (by decide)) (irq f5) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF60 (by decide) rfl) ?_
    have f6 := (cmp_3C (c.p.ram 0x57) 1 _).trans f5
    refine one (bpl (b := 0x1D) (n := 0xDF64) (t := 0xDF81) (Push.rom (by decide)) (irq f6) (B (by decide)) (B (by decide)) (by decide) (by decide) (by decide)) q0 (ok 0xDF62 (by decide) rfl) ?_
    rw [cmp_n]
    split
    · exact stay f6 (.inr rfl)
    · rename_i hv
      refine one (lda_imm (b := 1) (n := 0xDF66) (Push.rom (by decide)) (irq f6) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF64 (by decide) rfl) ?_
      exact T ((nz_3C _ 1).trans f6) (.inr ⟨rfl, rfl, hv⟩)
  · rename_i h0
    have x1 : c.p.ram (0 : UInt8).toUInt16 - 1 + 1 = 1 := by
      rw [show c.p.ram (0 : UInt8).toUInt16 - 1 = 0 from Classical.not_not.1 fun e => h0 ((nz_2 _ _).2 e)]; rfl
    refine one (inx (n := 0xDF55) (Push.rom (by decide)) (irq f4) (B (by decide)) (by decide)) q0 (ok 0xDF54 (by decide) rfl) ?_
    have f5 := (nz_3C _ (c.p.ram (0 : UInt8).toUInt16 - 1 + 1)).trans f4
    refine one (cpy_imm (b := 0) (n := 0xDF57) (Push.rom (by decide)) (irq f5) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF55 (by decide) rfl) ?_
    have f6 := (cmp_3C (c.p.ram 0x57) 0 _).trans f5
    refine one (bmi (b := 0x28) (n := 0xDF59) (t := 0xDF81) (Push.rom (by decide)) (irq f6) (B (by decide)) (B (by decide)) (by decide) (by decide) (by decide)) q0 (ok 0xDF57 (by decide) rfl) ?_
    rw [cmp_n]
    split
    · exact stay f6 (.inl x1)
    · rename_i hv
      refine one (lda_imm (b := 0xFF) (n := 0xDF5B) (Push.rom (by decide)) (irq f6) (B (by decide)) (B (by decide)) (by decide)) q0 (ok 0xDF59 (by decide) rfl) ?_
      have f7 := (nz_3C _ 0xFF).trans f6
      refine one (jmp (b := 0x66) (c := 0xDF) (n := 0xDF66) (Push.rom (by decide)) (irq f7) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide)) q0 (ok 0xDF5B (by decide) rfl) ?_
      exact T f7 (.inl ⟨rfl, x1, by simpa using hv⟩)
end

/-! ## On to the end of the routine -/

section
set_option maxRecDepth 20000
variable {prg : Ram} {pc : UInt16} (r : Rom pc) {a x y s p : UInt8} {m : Ram} (hi : p &&& 4 ≠ 0)
include r hi
theorem txa (h0 : prg (pc &&& 0x7FFF) = 0x8A) {n : UInt16} (hn : pc + 1 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, x, x, y, s, nz p x⟩, m) := by
  subst hn
  ins1 [h0]
theorem eor_imm {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x49) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a ^^^ b, x, y, s, nz p (a ^^^ b)⟩, m) := by
  subst hn
  ins1 [h0, h1, aluFn]
theorem and_abs {b c : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x2D) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) (hr : base b c < 0x800) {n : UInt16} (hn : pc + 3 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a &&& m (base b c), x, y, s, nz p (a &&& m (base b c))⟩, m) := by
  subst hn
  have e1 : base b c < 0x2000 := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e2 : base b c &&& 0x7FF = base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  ins1 [h0, h1, h2, e1, e2, aluFn]
end
end Smb.Level.Bump

namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
open Smb.Sim.Reader (nxt upd upd_same upd_other)
open Smb.Level.Ins (Rom irq)
open Smb.Level.Scroll (nz_3C)

/-- `txa`, `eor #$FF`, `and $490`, `sta $490`. -/
def bitCode : List (UInt16 × UInt8) :=
  [(0xDF81, 0x8A), (0xDF82, 0x49), (0xDF83, 0xFF), (0xDF84, 0x2D), (0xDF85, 0x90), (0xDF86, 4), (0xDF87, 0x8D), (0xDF88, 0x90), (0xDF89, 4)]
theorem bit_code : bitCode.all (fun q => romB q.1 == q.2 && decide (0x8000 ≤ q.1)) = true := by native_decide
theorem bit_byte {s : Plain} (hc : Code romB s) {a : UInt16} {v : UInt8} (h : bitCode.contains (a, v) = true) : s.prg (a &&& 0x7FFF) = v := by
  have k := List.all_eq_true.1 bit_code _ (by simpa using h)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  exact (hc _ k.2).trans k.1

/-- `$490` behind it: bit 0 or bit 1 is cleared, a box for each. -/
def bitsOff : VS → List VS
  | .top => [.top]
  | .set l => [.set (l.map (· &&& 0xFE)), .set (l.map (· &&& 0xFD))]
theorem bits_off {v : VS} {u x : UInt8} (h : v.mem u = true) (hx : x = 1 ∨ x = 2) : ∃ w ∈ bitsOff v, w.mem ((x ^^^ 0xFF) &&& u) = true := by
  cases v with
  | top => exact ⟨.top, List.mem_singleton.2 rfl, rfl⟩
  | set l =>
    have h : u ∈ l := by simpa [VS.mem] using h
    rcases hx with rfl | rfl
    · refine ⟨_, List.mem_cons_self .., ?_⟩
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map]
      exact ⟨u, h, by bv_decide⟩
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map]
      exact ⟨u, h, by bv_decide⟩

def sideCut (g : Global) : Cut where
  pc := 0xDF4B
  pre b := b.p.sub (.set flags)
  after b := (bitsOff (known g b 0x490)).map fun w => { b with
    pc := 0xDF8A, a := .top, x := .top, y := .top, p := .set flags,
    cells := Cells.set (b.cells.filter fun c => ![0, 0x57, 0x6D, 0x86, 0x785, 0x490].contains c.1) 0x490 w }

/-- The push, and `$490` behind it: if bit 0 is still set the wall was on his left, and he is where he was or a pixel further right. -/
def SideStep (r r' : Ram) : Prop :=
  ∃ m, Push.Pushed r m ∧ (∀ i, i ≠ 0x490 → r' i = m i) ∧ (r' 0x490 &&& 1 = 1 → Push.px m = Push.px r ∨ Push.px m = (Push.px r + 1) % 65536)

def sideJoint (A : Area) (hl : A.limitsOk = true) (hf : A.pushOk = true) (hc : A.puts [(0x490, .top)] = true) : Joint A where
  cut := sideCut A.G
  eff := SideStep
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    have fl := mem_flags _ (VS.sub_sound hpre hh.p)
    refine (Bump.side (S := A.spec) (V := V) (s := x.s) ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp⟩ fl (by decide)
      fun m hm => Area.quiet_keep (f.mem.quiet hl) (fun a ha => hm a (by revert a; decide))).bind ?_
    rintro c1 ⟨a1, x1, y1, p1, m, I, f1, eff⟩
    have B {a v} (h : bitCode.contains (a, v) = true) := bit_byte f.code (a := a) (v := v) h
    have pd : Push.Pushed c.p.ram m := ⟨eff.1, eff.2.2.imp id fun h => ⟨h.1, h.2.imp (·.2) (·.2)⟩⟩
    have m1 : A.Mem m := f.mem.pushed hl hf pd
    have R : ∀ a ∈ ([0xDF81, 0xDF82, 0xDF84, 0xDF87] : List UInt16), Rom a := by
      intro a ha
      have k : ∀ a ∈ ([0xDF81, 0xDF82, 0xDF84, 0xDF87] : List UInt16), 0x8000 ≤ a ∧ a ≤ 0xFFF0 ∧ a ≠ 0x90CC := by decide
      exact ⟨(k a ha).1, (k a ha).2.1, (k a ha).2.2⟩
    have ok : ∀ a ∈ ([0xDF81, 0xDF82, 0xDF84, 0xDF87] : List UInt16), a ≠ 0x8178 ∧ a ≠ Plan.idlePC ∧ a ∉ V := by decide
    refine Scroll.one (Bump.txa (n := 0xDF82) (R _ (by decide)) (irq f1) (B (by decide)) (by decide)) (m1.quiet hl) (ok 0xDF81 (by decide)) ?_ c1 I
    have f2 := (nz_3C p1 x1).trans f1
    refine Scroll.one (Bump.eor_imm (b := 0xFF) (n := 0xDF84) (R _ (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide)) (m1.quiet hl) (ok 0xDF82 (by decide)) ?_
    have f3 := (nz_3C (nz p1 x1) (x1 ^^^ 0xFF)).trans f2
    refine Scroll.one (Bump.and_abs (b := 0x90) (c := 4) (n := 0xDF87) (R _ (by decide)) (irq f3) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      (m1.quiet hl) (ok 0xDF84 (by decide)) ?_
    have f4 := (nz_3C _ ((x1 ^^^ 0xFF) &&& m (base 0x90 4))).trans f3
    refine Scroll.one (Ins.sta_abs (b := 0x90) (c := 4) (n := 0xDF8A) (R _ (by decide)) (irq f4) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      (m1.quiet hl) (ok 0xDF87 (by decide)) ?_
    rw [show base 0x90 4 = 0x490 by decide]
    have m2 : A.Mem (upd m 0x490 ((x1 ^^^ 0xFF) &&& m 0x490)) := m1.put1 hl hc (v := .top) (List.mem_singleton.2 rfl) rfl
    intro c' J
    have o {i : UInt16} (h : i ≠ 0x490) : c'.p.ram i = m i := by rw [J.ram]; exact upd_other _ _ _ _ h
    have m' : A.Mem c'.p.ram := by rw [J.ram]; exact m2
    obtain ⟨w, hw, mw⟩ := bits_off (v := known A.G x 0x490) (by have k := known_mem hh 0x490; rw [← eff.1 _ (by decide)] at k; exact k) eff.2.1
    refine Thru.done J.bad (m'.quiet hl) ⟨⟨_, List.mem_map.2 ⟨w, hw, rfl⟩, fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, m'⟩, ⟨m, pd, fun i h => o h, fun odd => ?_⟩,
      fun a ha => (o (by revert a; decide)).trans (eff.1 a (by revert a; decide))⟩
    · refine ⟨by rw [J.regs], by rw [J.regs], rfl, rfl, rfl, by rw [J.regs]; exact flags_mem _ f4, by rw [J.regs]; exact irq f4, J.bad, fun d hd => ?_, m'.glob, fun _ _ => rfl⟩
      rcases mem_set hd with rfl | hd
      · show w.mem (c'.p.ram 0x490) = true
        rw [J.ram, upd_same]
        exact mw
      obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
      simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hn
      rw [o hn.2.2.2.2.2, eff.1 d.1 (by simp only [Push.pushed, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1⟩)]
      exact hh.cells d hd
    · have x2 : x1 ≠ 1 := by
        rintro rfl
        rw [J.ram, upd_same] at odd
        revert odd; generalize m 0x490 = u; bv_decide
      rcases eff.2.2 with h | ⟨_, h | h⟩
      · exact .inl (by simp only [Push.px, h.2.1, h.2.2])
      · exact absurd h.1 x2
      · exact .inr h.2.2

#print axioms sideJoint
end Smb.Level.Play
