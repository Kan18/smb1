import Smb.Level.InsProbe
import Smb.Bound.SweepPixel

/-!
# The right foot's probe of the block buffer

`$DD07` to `$DD0A`: `DoFootCheck` calls `BlockBufferColli_Feet` (`$E3E8`) for the second time, for the point 12 pixels right
of Mario's position and 32 below. `foot`: the tile that comes back in A is the one the block buffer has at that point,
`Sweep.Pixel.cell`, whatever the size of Mario, and only `$02` to `$07` and the stack below are written.
-/
namespace Smb.Level.Probe
open Smb Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Sim Smb.Sim.Reader Scroll Ins
open Smb.Bound.Sweep (Pixel.col Pixel.cell)

/-- The cells it writes. -/
def used : List UInt16 := [2, 3, 4, 5, 6, 7, 0x1EF, 0x1F0, 0x1F1, 0x1F2, 0x1F3, 0x1F4]

/-- The block buffer's cell under the right foot. -/
def spot (r : Ram) : UInt16 := Pixel.cell (r 0x6D) (r 0x86) 12 (r 0xCE) 32

def code : List (UInt16 × UInt8) :=
  [(0xDD07, 0x20), (0xDD08, 0xE8), (0xDD09, 0xE3),
   (0xE3B2, 0x0C), (0xE3B9, 0x0C), (0xE3C0, 0x0C), (0xE3CE, 0x20), (0xE3D5, 0x20), (0xE3DC, 0x20),
   (0xE3E8, 0xC8), (0xE3E9, 0xA9), (0xE3EA, 0), (0xE3EB, 0x2C), (0xE3EC, 0xA9), (0xE3ED, 1), (0xE3EE, 0xA2), (0xE3EF, 0),
   (0xE3F0, 0x48), (0xE3F1, 0x84), (0xE3F2, 4), (0xE3F3, 0xB9), (0xE3F4, 0xB0), (0xE3F5, 0xE3), (0xE3F6, 0x18), (0xE3F7, 0x75),
   (0xE3F8, 0x86), (0xE3F9, 0x85), (0xE3FA, 5), (0xE3FB, 0xB5), (0xE3FC, 0x6D), (0xE3FD, 0x69), (0xE3FE, 0), (0xE3FF, 0x29),
   (0xE400, 1), (0xE401, 0x4A), (0xE402, 5), (0xE403, 5), (0xE404, 0x6A), (0xE405, 0x4A), (0xE406, 0x4A), (0xE407, 0x4A),
   (0xE408, 0x20), (0xE409, 0xE1), (0xE40A, 0x9B), (0xE40B, 0xA4), (0xE40C, 4), (0xE40D, 0xB5), (0xE40E, 0xCE), (0xE40F, 0x18),
   (0xE410, 0x79), (0xE411, 0xCC), (0xE412, 0xE3), (0xE413, 0x29), (0xE414, 0xF0), (0xE415, 0x38), (0xE416, 0xE9), (0xE417, 0x20),
   (0xE418, 0x85), (0xE419, 2), (0xE41A, 0xA8), (0xE41B, 0xB1), (0xE41C, 6), (0xE41D, 0x85), (0xE41E, 3), (0xE41F, 0xA4),
   (0xE420, 4), (0xE421, 0x68), (0xE422, 0xD0), (0xE423, 5), (0xE424, 0xB5), (0xE425, 0xCE), (0xE426, 0x4C), (0xE427, 0x2B),
   (0xE428, 0xE4), (0xE42B, 0x29), (0xE42C, 0x0F), (0xE42D, 0x85), (0xE42E, 4), (0xE42F, 0xA5), (0xE430, 3), (0xE431, 0x60),
   (0x9BDD, 0), (0x9BDE, 0xD0), (0x9BDF, 5), (0x9BE0, 5), (0x9BE1, 0x48), (0x9BE2, 0x4A), (0x9BE3, 0x4A), (0x9BE4, 0x4A),
   (0x9BE5, 0x4A), (0x9BE6, 0xA8), (0x9BE7, 0xB9), (0x9BE8, 0xDF), (0x9BE9, 0x9B), (0x9BEA, 0x85), (0x9BEB, 7), (0x9BEC, 0x68),
   (0x9BED, 0x29), (0x9BEE, 0x0F), (0x9BEF, 0x18), (0x9BF0, 0x79), (0x9BF1, 0xDD), (0x9BF2, 0x9B), (0x9BF3, 0x85), (0x9BF4, 6),
   (0x9BF5, 0x60)]

theorem rom_code : code.all (fun q => romB q.1 == q.2 && decide (0x8000 ≤ q.1)) = true := by native_decide

theorem byte {s : Plain} (hc : Code romB s) {a : UInt16} {v : UInt8} (h : code.contains (a, v) = true) :
    s.prg (a &&& 0x7FFF) = v := by
  have k := List.all_eq_true.1 rom_code _ (by simpa using h)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  exact (hc _ k.2).trans k.1

def pcs : List UInt16 := [0xDD07, 0xE3E8, 0xE3E9, 0xE3EB, 0xE3EE, 0xE3F0, 0xE3F1, 0xE3F3, 0xE3F6, 0xE3F7, 0xE3F9, 0xE3FB, 0xE3FD,
  0xE3FF, 0xE401, 0xE402, 0xE404, 0xE405, 0xE406, 0xE407, 0xE408, 0xE40B, 0xE40D, 0xE40F, 0xE410, 0xE413, 0xE415, 0xE416, 0xE418,
  0xE41A, 0xE41B, 0xE41D, 0xE41F, 0xE421, 0xE422, 0xE424, 0xE426, 0xE42B, 0xE42D, 0xE42F, 0xE431, 0x9BE1, 0x9BE2, 0x9BE3, 0x9BE4,
  0x9BE5, 0x9BE6, 0x9BE7, 0x9BEA, 0x9BEC, 0x9BED, 0x9BEF, 0x9BF0, 0x9BF3, 0x9BF5]

theorem pcs_ok {V : List UInt16} (hV : ∀ a ∈ pcs, a ∉ V) {r : Regs} (a : UInt16) (h : a ∈ pcs) (e : r.pc = a) :
    r.pc ≠ 0x8178 ∧ r.pc ≠ Plan.idlePC ∧ r.pc ∉ V := by
  have k : ∀ a ∈ pcs, a ≠ 0x8178 ∧ a ≠ Plan.idlePC := by decide
  rw [e]; exact ⟨(k a h).1, (k a h).2, hV a h⟩

theorem rom {a : UInt16} (h : a ∈ pcs) : Rom a := by
  have k : ∀ a ∈ pcs, 0x8000 ≤ a ∧ a ≤ 0xFFF0 ∧ a ≠ 0x90CC := by decide
  exact ⟨(k a h).1, (k a h).2.1, (k a h).2.2⟩

/-- The column, as the shifts work it out. `c` is the carry out of the first addition. -/
theorem col_eq (pg x dx c : UInt8) (hc : c = if dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0) :
    ((((((pg + c) &&& 1) >>> 1 ||| (dx + x)) >>> 1 ||| (((pg + c) &&& 1) &&& 1) <<< 7) >>> 1) >>> 1) >>> 1 = Pixel.col pg x dx := by
  subst hc
  unfold Pixel.col
  bv_decide

/-- The low byte of the column's address. -/
def lo (c : UInt8) : UInt8 := (c &&& 0x0F) + (bif c >>> 4 == 0 then 0 else 0xD0)
def row (y : UInt8) : UInt8 := ((y + 32) &&& 0xF0) - 0x20

theorem cell_eq (pg x y : UInt8) : Pixel.cell pg x 12 y 32 = (base (lo (Pixel.col pg x 12)) 5 + (row y).toUInt16) &&& 0x7FF := by
  unfold Pixel.cell lo row base
  generalize Pixel.col pg x 12 = c
  bv_decide

theorem col_le (pg x dx : UInt8) : Pixel.col pg x dx ≤ 31 := by unfold Pixel.col; bv_decide
theorem lo_page (c : UInt8) : base (lo c) 5 ≤ 0x1F00 := by unfold base; generalize lo c = l; bv_decide
theorem col_hi {c : UInt8} (h : c ≤ 31) : c >>> 1 >>> 1 >>> 1 >>> 1 = 0 ∧ c >>> 4 = 0 ∨ c >>> 1 >>> 1 >>> 1 >>> 1 = 1 ∧ c >>> 4 = 1 := by bv_decide

section
variable {S : Spec} {V : List UInt16} {prg : Ram} {r : Ram}

/-- What is known where it ends. -/
structure Found (prg r : Ram) (y : UInt8) (c' : Plan.Core) : Prop where
  is : ∃ p m, Is prg ⟨0xDD0A, r (spot r), 0, y, 0xF4, p⟩ m c' ∧ p &&& 0x3C = 0x24
  other : ∀ i, i ∉ used → c'.p.ram i = r i
  row : c'.p.ram 2 = row (r 0xCE)
  tile : c'.p.ram 3 = r (spot r)
  nib : c'.p.ram 4 ≤ 15
  lo : c'.p.ram 6 = lo (Pixel.col (r 0x6D) (r 0x86) 12)
  hi : c'.p.ram 7 = 5

theorem out {m r : Ram} {a : UInt16} {v : UInt8} (ha : a ∈ used) (h : ∀ i, i ∉ used → m i = r i) : ∀ i, i ∉ used → upd m a v i = r i :=
  fun i hi => (upd_other _ _ _ _ (by rintro rfl; exact hi ha)).trans (h i hi)

/-- From `$E40B`: the row, the read, and the return. -/
theorem read (B : ∀ {a : UInt16} {v : UInt8}, code.contains (a, v) = true → prg (a &&& 0x7FFF) = v) (hV : ∀ a ∈ pcs, a ∉ V)
    (quiet : ∀ m : Ram, (∀ a, a ∉ used → m a = r a) → S.out m = false) (on : r 0xCE < 0xD0) {a x y p k : UInt8} {m : Ram}
    (hk : k = 2 ∨ k = 9 ∨ k = 16) (hp : p &&& 0x3C = 0x24) (hx : x = 0) (u : ∀ i, i ∉ used → m i = r i) (m4 : m 4 = k)
    (m6 : m 6 = lo (Pixel.col (r 0x6D) (r 0x86) 12)) (m7 : m 7 = 5) (f2 : m 0x1F2 = 0) (f3 : m 0x1F3 = 0x09) (f4 : m 0x1F4 = 0xDD) :
    ∀ c, Is prg ⟨0xE40B, a, x, y, 0xF1, p⟩ m c → Thru S V c (Found prg r k) := by
  subst hx
  have ok {r : Regs} (a : UInt16) (h : a ∈ pcs) (e : r.pc = a) := pcs_ok hV a h e
  have mCE : m 0xCE = r 0xCE := u _ (by decide)
  have tab : prg (base 0xCC 0xE3 + k.toUInt16 &&& 0x7FFF) = 0x20 := by
    rcases hk with rfl | rfl | rfl <;> exact B (by decide)
  refine one (ldy_zp (b := 4) (n := 0xE40D) (rom (by decide)) (irq hp) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u) (ok 0xE40B (by decide) rfl) ?_
  rw [show (4 : UInt8).toUInt16 = 4 by decide, m4]
  have g1 := (nz_3C p k).trans hp
  generalize nz p k = p1 at g1 ⊢
  refine one (lda_zp0 (b := 0xCE) (n := 0xE40F) (rom (by decide)) (irq g1) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u) (ok 0xE40D (by decide) rfl) ?_
  rw [show (0xCE : UInt8).toUInt16 = 0xCE by decide, mCE]
  have g2 := (nz_3C p1 (r 0xCE)).trans g1
  generalize nz p1 (r 0xCE) = p2 at g2 ⊢
  refine one (clc (n := 0xE410) (rom (by decide)) (irq g2) (B (by decide)) (by decide)) (quiet _ u) (ok 0xE40F (by decide) rfl) ?_
  have g3 := (clr_3C p2).trans g2
  refine one (adc_rom (b := 0xCC) (c := 0xE3) (n := 0xE413) (rom (by decide)) (irq g3) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) tab (by decide)) (quiet _ u) (ok 0xE410 (by decide) rfl) ?_
  rw [add_low]
  have g4 := (add_3C (r 0xCE) 0x20 _).trans g3
  generalize (aluFn 3 (r 0xCE) 0x20 (p2 &&& ~~~1)).2 = p4 at g4 ⊢
  refine one (and_imm (b := 0xF0) (n := 0xE415) (rom (by decide)) (irq g4) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u) (ok 0xE413 (by decide) rfl) ?_
  have g5 := (nz_3C p4 ((r 0xCE + 0x20) &&& 0xF0)).trans g4
  generalize nz p4 ((r 0xCE + 0x20) &&& 0xF0) = p5 at g5 ⊢
  refine one (sec (n := 0xE416) (rom (by decide)) (irq g5) (B (by decide)) (by decide)) (quiet _ u) (ok 0xE415 (by decide) rfl) ?_
  have g6 := (sec_3C p5).trans g5
  refine one (sbc_imm (b := 0x20) (n := 0xE418) (rom (by decide)) (irq g6) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u) (ok 0xE416 (by decide) rfl) ?_
  rw [sbc_val _ _ _ (sec_c p5)]
  have g7 := (sbc_3C ((r 0xCE + 0x20) &&& 0xF0) 0x20 _).trans g6
  generalize (aluFn 7 ((r 0xCE + 0x20) &&& 0xF0) 0x20 (p5 ||| 1)).2 = p7 at g7 ⊢
  rw [show ((r 0xCE + 0x20) &&& 0xF0) - 0x20 = row (r 0xCE) from rfl]
  refine one (sta_zp (b := 2) (n := 0xE41A) (rom (by decide)) (irq g7) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u) (ok 0xE418 (by decide) rfl) ?_
  rw [show (2 : UInt8).toUInt16 = 2 by decide]
  have u1 := out (v := row (r 0xCE)) (a := 2) (by decide) u
  refine one (tay (n := 0xE41B) (rom (by decide)) (irq g7) (B (by decide)) (by decide)) (quiet _ u1) (ok 0xE41A (by decide) rfl) ?_
  have g8 := (nz_3C p7 (row (r 0xCE))).trans g7
  generalize nz p7 (row (r 0xCE)) = p8 at g8 ⊢
  have cell : base (lo (Pixel.col (r 0x6D) (r 0x86) 12)) 5 + (row (r 0xCE)).toUInt16 &&& 0x7FF = spot r := (cell_eq _ _ _).symm
  have res := Smb.Bound.Sweep.Pixel.resident (r 0x6D) (r 0x86) 12 (r 0xCE) on
  have free : spot r ∉ used := by
    intro h
    have k : ∀ a ∈ used, ¬ 0x500 ≤ a := by decide
    exact k _ h res.1
  refine one (lda_indy (b := 6) (l := lo (Pixel.col (r 0x6D) (r 0x86) 12)) (h := 5) (n := 0xE41D) (rom (by decide)) (irq g8) (B (by decide)) (B (by decide))
    ((upd_other _ _ _ _ (by decide)).trans m6) ((upd_other _ _ _ _ (by decide)).trans m7) (lo_page _) (by decide)) (quiet _ u1) (ok 0xE41B (by decide) rfl) ?_
  rw [cell, u1 _ free]
  have g9 := (nz_3C p8 (r (spot r))).trans g8
  generalize nz p8 (r (spot r)) = p9 at g9 ⊢
  refine one (sta_zp (b := 3) (n := 0xE41F) (rom (by decide)) (irq g9) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u1) (ok 0xE41D (by decide) rfl) ?_
  rw [show (3 : UInt8).toUInt16 = 3 by decide]
  have u2 := out (v := r (spot r)) (a := 3) (by decide) u1
  generalize hm : upd (upd m 2 (row (r 0xCE))) 3 (r (spot r)) = m2 at u2 ⊢
  have e (i : UInt16) (h2 : i ≠ 2) (h3 : i ≠ 3) : m2 i = m i := by rw [← hm]; exact (upd_other _ _ _ _ h3).trans (upd_other _ _ _ _ h2)
  have n2 : m2 2 = row (r 0xCE) := by rw [← hm]; exact (upd_other _ _ _ _ (by decide)).trans (upd_same _ _ _)
  have n3 : m2 3 = r (spot r) := by rw [← hm]; exact upd_same _ _ _
  refine one (ldy_zp (b := 4) (n := 0xE421) (rom (by decide)) (irq g9) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u2) (ok 0xE41F (by decide) rfl) ?_
  rw [show (4 : UInt8).toUInt16 = 4 by decide, e 4 (by decide) (by decide), m4]
  have g10 := (nz_3C p9 k).trans g9
  generalize nz p9 k = p10 at g10 ⊢
  refine one (pla (s := 0xF1) (v := 0) (n := 0xE422) (rom (by decide)) (irq g10) (B (by decide)) (by rw [show stack (0xF1 + 1) = 0x1F2 by decide]; exact (e _ (by decide) (by decide)).trans f2) (by decide)) (quiet _ u2) (ok 0xE421 (by decide) rfl) ?_
  have g11 := (nz_3C p10 0).trans g10
  refine one (bne (b := 5) (n := 0xE424) (t := 0xE429) (rom (by decide)) (irq g11) (B (by decide)) (B (by decide)) (by decide) (by decide) (by decide)) (quiet _ u2) (ok 0xE422 (by decide) rfl) ?_
  rw [ite_eq_right fun h => (nz_2 _ _).1 h rfl]
  generalize nz p10 0 = p11 at g11 ⊢
  refine one (lda_zp0 (b := 0xCE) (n := 0xE426) (rom (by decide)) (irq g11) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u2) (ok 0xE424 (by decide) rfl) ?_
  generalize m2 (0xCE : UInt8).toUInt16 = w
  have g12 := (nz_3C p11 w).trans g11
  generalize nz p11 w = p12 at g12 ⊢
  refine one (jmp (b := 0x2B) (c := 0xE4) (n := 0xE42B) (rom (by decide)) (irq g12) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide)) (quiet _ u2) (ok 0xE426 (by decide) rfl) ?_
  refine one (and_imm (b := 0x0F) (n := 0xE42D) (rom (by decide)) (irq g12) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u2) (ok 0xE42B (by decide) rfl) ?_
  have g13 := (nz_3C p12 (w &&& 0x0F)).trans g12
  generalize nz p12 (w &&& 0x0F) = p13 at g13 ⊢
  refine one (sta_zp (b := 4) (n := 0xE42F) (rom (by decide)) (irq g13) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u2) (ok 0xE42D (by decide) rfl) ?_
  rw [show (4 : UInt8).toUInt16 = 4 by decide]
  have u3 := out (v := w &&& 0x0F) (a := 4) (by decide) u2
  have d {v : UInt8} (i : UInt16) (h : i ≠ 4) : upd m2 4 v i = m2 i := upd_other _ _ _ _ h
  refine one (lda_zp (b := 3) (n := 0xE431) (rom (by decide)) (irq g13) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xE42F (by decide) rfl) ?_
  rw [show (3 : UInt8).toUInt16 = 3 by decide, d 3 (by decide), n3]
  have g14 := (nz_3C p13 (r (spot r))).trans g13
  refine one (rts (s := 0xF1 + 1) (l := 0x09) (h := 0xDD) (n := 0xDD0A) (rom (by decide)) (irq g14) (B (by decide))
    (by rw [show stack (0xF1 + 1 + 1) = 0x1F3 by decide]; exact (d _ (by decide)).trans ((e _ (by decide) (by decide)).trans f3))
    (by rw [show stack (0xF1 + 1 + 2) = 0x1F4 by decide]; exact (d _ (by decide)).trans ((e _ (by decide) (by decide)).trans f4)) (by decide) (by decide)) (quiet _ u3) (ok 0xE431 (by decide) rfl) ?_
  intro c' I
  refine Thru.done I.bad (by rw [I.ram]; exact quiet _ u3) ⟨⟨_, _, ⟨I.regs, I.ram, I.prg, I.bad, I.nmi⟩, g14⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [I.ram]
  · exact u3
  · exact (d _ (by decide)).trans n2
  · exact (d _ (by decide)).trans n3
  · rw [upd_same]; bv_decide
  · exact (d _ (by decide)).trans ((e _ (by decide) (by decide)).trans m6)
  · exact (d _ (by decide)).trans ((e _ (by decide) (by decide)).trans m7)

/-- `GetBlockBufferAddr`, from `$9BE1` with the column in A. -/
theorem addr (B : ∀ {a : UInt16} {v : UInt8}, code.contains (a, v) = true → prg (a &&& 0x7FFF) = v) (hV : ∀ a ∈ pcs, a ∉ V)
    (quiet : ∀ m : Ram, (∀ a, a ∉ used → m a = r a) → S.out m = false) (on : r 0xCE < 0xD0) {x y p k : UInt8} {m : Ram}
    (hk : k = 2 ∨ k = 9 ∨ k = 16) (hp : p &&& 0x3C = 0x24) (hx : x = 0) (u : ∀ i, i ∉ used → m i = r i) (m4 : m 4 = k)
    (f0 : m 0x1F0 = 0x0A) (f1 : m 0x1F1 = 0xE4) (f2 : m 0x1F2 = 0) (f3 : m 0x1F3 = 0x09) (f4 : m 0x1F4 = 0xDD) :
    ∀ c, Is prg ⟨0x9BE1, Pixel.col (r 0x6D) (r 0x86) 12, x, y, 0xEF, p⟩ m c → Thru S V c (Found prg r k) := by
  have ok {r : Regs} (a : UInt16) (h : a ∈ pcs) (e : r.pc = a) := pcs_ok hV a h e
  have R := fun {a x y p m} => read (S := S) (V := V) B hV quiet on (a := a) (x := x) (y := y) (p := p) (m := m) hk
  have cl := col_le (r 0x6D) (r 0x86) 12
  generalize Pixel.col (r 0x6D) (r 0x86) 12 = w at R cl ⊢
  refine one (pha (n := 0x9BE2) (rom (by decide)) (irq hp) (B (by decide)) (by decide)) (quiet _ u) (ok 0x9BE1 (by decide) rfl) ?_
  rw [show stack 0xEF = 0x1EF by decide]
  have u1 := out (v := w) (a := 0x1EF) (by decide) u
  have d1 (i : UInt16) (h : i ≠ 0x1EF) : upd m 0x1EF w i = m i := upd_other _ _ _ _ h
  have dw : upd m 0x1EF w 0x1EF = w := upd_same _ _ _
  generalize upd m 0x1EF w = m1 at u1 d1 dw ⊢
  refine one (lsr (n := 0x9BE3) (rom (by decide)) (irq hp) (B (by decide)) (by decide)) (quiet _ u1) (ok 0x9BE2 (by decide) rfl) ?_
  have g1 := (shift_3C w p (w >>> 1)).trans hp
  generalize nz ((p &&& ~~~CPU.FC) ||| (w &&& 1)) (w >>> 1) = p1 at g1 ⊢
  refine one (lsr (n := 0x9BE4) (rom (by decide)) (irq g1) (B (by decide)) (by decide)) (quiet _ u1) (ok 0x9BE3 (by decide) rfl) ?_
  have g2 := (shift_3C (w >>> 1) p1 (w >>> 1 >>> 1)).trans g1
  generalize nz ((p1 &&& ~~~CPU.FC) ||| (w >>> 1 &&& 1)) (w >>> 1 >>> 1) = p2 at g2 ⊢
  refine one (lsr (n := 0x9BE5) (rom (by decide)) (irq g2) (B (by decide)) (by decide)) (quiet _ u1) (ok 0x9BE4 (by decide) rfl) ?_
  have g3 := (shift_3C (w >>> 1 >>> 1) p2 (w >>> 1 >>> 1 >>> 1)).trans g2
  generalize nz ((p2 &&& ~~~CPU.FC) ||| (w >>> 1 >>> 1 &&& 1)) (w >>> 1 >>> 1 >>> 1) = p3 at g3 ⊢
  refine one (lsr (n := 0x9BE6) (rom (by decide)) (irq g3) (B (by decide)) (by decide)) (quiet _ u1) (ok 0x9BE5 (by decide) rfl) ?_
  have g4 := (shift_3C (w >>> 1 >>> 1 >>> 1) p3 (w >>> 1 >>> 1 >>> 1 >>> 1)).trans g3
  generalize nz ((p3 &&& ~~~CPU.FC) ||| (w >>> 1 >>> 1 >>> 1 &&& 1)) (w >>> 1 >>> 1 >>> 1 >>> 1) = p4 at g4 ⊢
  refine one (tay (n := 0x9BE7) (rom (by decide)) (irq g4) (B (by decide)) (by decide)) (quiet _ u1) (ok 0x9BE6 (by decide) rfl) ?_
  have half := col_hi cl
  generalize w >>> 1 >>> 1 >>> 1 >>> 1 = q at half ⊢
  have g5 := (nz_3C p4 q).trans g4
  generalize nz p4 q = p5 at g5 ⊢
  have t1 : prg (base 0xDF 0x9B + q.toUInt16 &&& 0x7FFF) = 5 := by
    rcases half with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact B (by decide)
  have t2 : prg (base 0xDD 0x9B + q.toUInt16 &&& 0x7FFF) = bif w >>> 4 == 0 then 0 else 0xD0 := by
    rcases half with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> exact B (by decide)
  refine one (lda_rom (b := 0xDF) (c := 0x9B) (n := 0x9BEA) (rom (by decide)) (irq g5) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) t1 (by decide)) (quiet _ u1) (ok 0x9BE7 (by decide) rfl) ?_
  have g6 := (nz_3C p5 5).trans g5
  generalize nz p5 5 = p6 at g6 ⊢
  refine one (sta_zp (b := 7) (n := 0x9BEC) (rom (by decide)) (irq g6) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u1) (ok 0x9BEA (by decide) rfl) ?_
  rw [show (7 : UInt8).toUInt16 = 7 by decide]
  have u2 := out (v := 5) (a := 7) (by decide) u1
  have d2 (i : UInt16) (h : i ≠ 7) : upd m1 7 5 i = m1 i := upd_other _ _ _ _ h
  have d7 : upd m1 7 5 7 = 5 := upd_same _ _ _
  generalize upd m1 7 5 = m2 at u2 d2 d7 ⊢
  refine one (pla (s := 0xEF - 1) (v := w) (n := 0x9BED) (rom (by decide)) (irq g6) (B (by decide)) (by rw [show stack (0xEF - 1 + 1) = 0x1EF by decide]; exact (d2 _ (by decide)).trans dw) (by decide)) (quiet _ u2) (ok 0x9BEC (by decide) rfl) ?_
  have g7 := (nz_3C p6 w).trans g6
  generalize nz p6 w = p7 at g7 ⊢
  refine one (and_imm (b := 0x0F) (n := 0x9BEF) (rom (by decide)) (irq g7) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u2) (ok 0x9BED (by decide) rfl) ?_
  have g8 := (nz_3C p7 (w &&& 0x0F)).trans g7
  generalize nz p7 (w &&& 0x0F) = p8 at g8 ⊢
  refine one (clc (n := 0x9BF0) (rom (by decide)) (irq g8) (B (by decide)) (by decide)) (quiet _ u2) (ok 0x9BEF (by decide) rfl) ?_
  have g9 := (clr_3C p8).trans g8
  refine one (adc_rom (b := 0xDD) (c := 0x9B) (n := 0x9BF3) (rom (by decide)) (irq g9) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) t2 (by decide)) (quiet _ u2) (ok 0x9BF0 (by decide) rfl) ?_
  rw [add_low, show (w &&& 0x0F) + (bif w >>> 4 == 0 then 0 else 0xD0) = lo w from rfl]
  have g10 := (add_3C (w &&& 0x0F) (bif w >>> 4 == 0 then 0 else 0xD0) _).trans g9
  generalize (aluFn 3 (w &&& 0x0F) (bif w >>> 4 == 0 then 0 else 0xD0) (p8 &&& ~~~1)).2 = p10 at g10 ⊢
  refine one (sta_zp (b := 6) (n := 0x9BF5) (rom (by decide)) (irq g10) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u2) (ok 0x9BF3 (by decide) rfl) ?_
  rw [show (6 : UInt8).toUInt16 = 6 by decide]
  have u3 := out (v := lo w) (a := 6) (by decide) u2
  have e (i : UInt16) (h1 : i ≠ 6) (h2 : i ≠ 7) (h3 : i ≠ 0x1EF) : upd m2 6 (lo w) i = m i :=
    (upd_other _ _ _ _ h1).trans ((d2 i h2).trans (d1 i h3))
  refine one (rts (s := 0xEF - 1 + 1) (l := 0x0A) (h := 0xE4) (n := 0xE40B) (rom (by decide)) (irq g10) (B (by decide))
    (by rw [show stack (0xEF - 1 + 1 + 1) = 0x1F0 by decide]; exact (e _ (by decide) (by decide) (by decide)).trans f0)
    (by rw [show stack (0xEF - 1 + 1 + 2) = 0x1F1 by decide]; exact (e _ (by decide) (by decide) (by decide)).trans f1) (by decide) (by decide)) (quiet _ u3) (ok 0x9BF5 (by decide) rfl) ?_
  exact R g10 hx u3 ((e _ (by decide) (by decide) (by decide)).trans m4) (upd_same _ _ _) ((upd_other _ _ _ _ (by decide)).trans d7)
    ((e _ (by decide) (by decide) (by decide)).trans f2) ((e _ (by decide) (by decide) (by decide)).trans f3) ((e _ (by decide) (by decide) (by decide)).trans f4)

/-- **The right foot's probe.** Y is the foot index less one, for one of the three sizes, and Mario is above the status of
the buffer's last row. -/
theorem foot {c : Plan.Core} (h : At 0xDD07 0xF4 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (hV : ∀ a ∈ pcs, a ∉ V)
    (hy : c.p.regs.y = 1 ∨ c.p.regs.y = 8 ∨ c.p.regs.y = 15) (on : c.p.ram 0xCE < 0xD0)
    (quiet : ∀ m : Ram, (∀ a, a ∉ used → m a = c.p.ram a) → S.out m = false) :
    Thru S V c (Found c.p.prg c.p.ram (c.p.regs.y + 1)) := by
  have B {a v} (h' : code.contains (a, v) = true) := byte h.code (a := a) (v := v) h'
  have ok {r : Regs} (a : UInt16) (h : a ∈ pcs) (e : r.pc = a) := pcs_ok hV a h e
  have is0 : Is c.p.prg ⟨0xDD07, c.p.regs.a, c.p.regs.x, c.p.regs.y, 0xF4, c.p.regs.p⟩ c.p.ram c := by
    refine ⟨?_, rfl, rfl, h.bad, h.nmiOff⟩
    have e1 := h.pc
    have e2 := h.sp
    generalize c.p.regs = g at e1 e2
    obtain ⟨_, _, _, _, _, _⟩ := g
    simp only at e1 e2; subst e1 e2; rfl
  revert is0
  generalize c.p.regs.a = a0
  generalize c.p.regs.x = x0
  generalize c.p.regs.y = y0 at hy ⊢
  generalize c.p.regs.p = p0 at hf ⊢
  have hk : y0 + 1 = 2 ∨ y0 + 1 = 9 ∨ y0 + 1 = 16 := by rcases hy with rfl | rfl | rfl <;> decide
  have G := fun {x y p m} => addr (S := S) (V := V) B hV quiet on (x := x) (y := y) (p := p) (m := m) hk
  generalize hk0 : y0 + 1 = k at hk G ⊢
  clear hy
  generalize c.p.prg = prg at B G ⊢
  generalize c.p.ram = r at on quiet G ⊢
  intro is0
  have tab : prg (base 0xB0 0xE3 + k.toUInt16 &&& 0x7FFF) = 0x0C := by
    rcases hk with rfl | rfl | rfl <;> exact B (by decide)
  have u0 : ∀ i, i ∉ used → r i = r i := fun _ _ => rfl
  refine one (jsr (b := 0xE8) (c := 0xE3) (n := 0xE3E8) (u := 0xDD) (v := 0x09) (rom (by decide)) (irq hf) (B (by decide)) (B (by decide)) (B (by decide))
    (by decide) (by decide) (by decide) (by decide)) (quiet _ u0) (ok 0xDD07 (by decide) rfl) ?_ c is0
  rw [show stack 0xF4 = 0x1F4 by decide, show stack (0xF4 - 1) = 0x1F3 by decide, show (0xF4 : UInt8) - 2 = 0xF2 by decide]
  have u1 := out (v := 0x09) (a := 0x1F3) (by decide) (out (v := 0xDD) (a := 0x1F4) (by decide) u0)
  have d3 : upd (upd r 0x1F4 0xDD) 0x1F3 0x09 0x1F3 = 0x09 := upd_same _ _ _
  have d4 : upd (upd r 0x1F4 0xDD) 0x1F3 0x09 0x1F4 = 0xDD := (upd_other _ _ _ _ (by decide)).trans (upd_same _ _ _)
  generalize upd (upd r 0x1F4 0xDD) 0x1F3 0x09 = m1 at u1 d3 d4 ⊢
  refine one (iny (n := 0xE3E9) (rom (by decide)) (irq hf) (B (by decide)) (by decide)) (quiet _ u1) (ok 0xE3E8 (by decide) rfl) ?_
  rw [hk0]
  have g1 := (nz_3C p0 k).trans hf
  generalize nz p0 k = p1 at g1 ⊢
  refine one (lda_imm (b := 0) (n := 0xE3EB) (rom (by decide)) (irq g1) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u1) (ok 0xE3E9 (by decide) rfl) ?_
  have g2 := (nz_3C p1 0).trans g1
  generalize nz p1 0 = p2 at g2 ⊢
  refine one (bit_abs (b := 0xA9) (c := 0x01) (n := 0xE3EE) (rom (by decide)) (irq g2) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide)) (quiet _ u1) (ok 0xE3EB (by decide) rfl) ?_
  have g3 := (bit_3C 0 (m1 (base 0xA9 0x01)) p2).trans g2
  generalize bitP 0 (m1 (base 0xA9 0x01)) p2 = p3 at g3 ⊢
  refine one (ldx_imm (b := 0) (n := 0xE3F0) (rom (by decide)) (irq g3) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u1) (ok 0xE3EE (by decide) rfl) ?_
  have g4 := (nz_3C p3 0).trans g3
  generalize nz p3 0 = p4 at g4 ⊢
  refine one (pha (n := 0xE3F1) (rom (by decide)) (irq g4) (B (by decide)) (by decide)) (quiet _ u1) (ok 0xE3F0 (by decide) rfl) ?_
  rw [show stack 0xF2 = 0x1F2 by decide, show (0xF2 : UInt8) - 1 = 0xF1 by decide]
  refine one (sty_zp (b := 4) (n := 0xE3F3) (rom (by decide)) (irq g4) (B (by decide)) (B (by decide)) (by decide)) (quiet _ (out (by decide) u1)) (ok 0xE3F1 (by decide) rfl) ?_
  rw [show (4 : UInt8).toUInt16 = 4 by decide]
  have u2 := out (v := k) (a := 4) (by decide) (out (v := 0) (a := 0x1F2) (by decide) u1)
  have e (i : UInt16) (h1 : i ≠ 4) (h2 : i ≠ 0x1F2) : upd (upd m1 0x1F2 0) 4 k i = m1 i := (upd_other _ _ _ _ h1).trans (upd_other _ _ _ _ h2)
  have s4 : upd (upd m1 0x1F2 0) 4 k 4 = k := upd_same _ _ _
  have s2 : upd (upd m1 0x1F2 0) 4 k 0x1F2 = 0 := (upd_other _ _ _ _ (by decide)).trans (upd_same _ _ _)
  have s3 := (e 0x1F3 (by decide) (by decide)).trans d3
  have s5 := (e 0x1F4 (by decide) (by decide)).trans d4
  clear e
  generalize upd (upd m1 0x1F2 0) 4 k = m2 at u2 s4 s2 s3 s5 ⊢
  refine one (lda_rom (b := 0xB0) (c := 0xE3) (n := 0xE3F6) (rom (by decide)) (irq g4) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) tab (by decide)) (quiet _ u2) (ok 0xE3F3 (by decide) rfl) ?_
  have g5 := (nz_3C p4 0x0C).trans g4
  generalize nz p4 0x0C = p5 at g5 ⊢
  refine one (clc (n := 0xE3F7) (rom (by decide)) (irq g5) (B (by decide)) (by decide)) (quiet _ u2) (ok 0xE3F6 (by decide) rfl) ?_
  have g6 := (clr_3C p5).trans g5
  refine one (adc_zp0 (b := 0x86) (n := 0xE3F9) (rom (by decide)) (irq g6) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u2) (ok 0xE3F7 (by decide) rfl) ?_
  rw [show (0x86 : UInt8).toUInt16 = 0x86 by decide, u2 0x86 (by decide), add_low]
  have g7 := (add_3C 0x0C (r 0x86) _).trans g6
  have c7 := adc_c 0x0C (r 0x86) (p5 &&& ~~~1)
  rw [show (p5 &&& ~~~(1 : UInt8)) &&& 1 = 0 by bv_decide, show (0 : UInt8).toUInt16 = 0 by decide, UInt16.add_zero] at c7
  generalize (aluFn 3 0x0C (r 0x86) (p5 &&& ~~~1)).2 = p7 at g7 c7 ⊢
  refine one (sta_zp (b := 5) (n := 0xE3FB) (rom (by decide)) (irq g7) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u2) (ok 0xE3F9 (by decide) rfl) ?_
  rw [show (5 : UInt8).toUInt16 = 5 by decide]
  have u3 := out (v := 0x0C + r 0x86) (a := 5) (by decide) u2
  have t5 : upd m2 5 (0x0C + r 0x86) 5 = 0x0C + r 0x86 := upd_same _ _ _
  have t (i : UInt16) (h : i ≠ 5) : upd m2 5 (0x0C + r 0x86) i = m2 i := upd_other _ _ _ _ h
  have t4 := (t 4 (by decide)).trans s4
  have t2 := (t 0x1F2 (by decide)).trans s2
  have t3 := (t 0x1F3 (by decide)).trans s3
  have t6 := (t 0x1F4 (by decide)).trans s5
  clear t
  generalize upd m2 5 (0x0C + r 0x86) = m3 at u3 t5 t4 t2 t3 t6 ⊢
  refine one (lda_zp0 (b := 0x6D) (n := 0xE3FD) (rom (by decide)) (irq g7) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xE3FB (by decide) rfl) ?_
  rw [show (0x6D : UInt8).toUInt16 = 0x6D by decide, u3 0x6D (by decide)]
  have g8 := (nz_3C p7 (r 0x6D)).trans g7
  have c8 := (Reader.nz_c p7 (r 0x6D)).trans c7
  generalize nz p7 (r 0x6D) = p8 at g8 c8 ⊢
  refine one (adc_imm (b := 0) (n := 0xE3FF) (rom (by decide)) (irq g8) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xE3FD (by decide) rfl) ?_
  have ce := col_eq (r 0x6D) (r 0x86) 0x0C (p8 &&& 1) c8
  rw [adc_val, UInt8.add_zero]
  have g9 := (add_3C (r 0x6D) 0 p8).trans g8
  generalize (aluFn 3 (r 0x6D) 0 p8).2 = p9 at g9 ⊢
  generalize r 0x6D + (p8 &&& 1) = w0 at ce ⊢
  refine one (and_imm (b := 1) (n := 0xE401) (rom (by decide)) (irq g9) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xE3FF (by decide) rfl) ?_
  have g10 := (nz_3C p9 (w0 &&& 1)).trans g9
  generalize nz p9 (w0 &&& 1) = p10 at g10 ⊢
  generalize w0 &&& 1 = w1 at ce ⊢
  refine one (lsr (n := 0xE402) (rom (by decide)) (irq g10) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xE401 (by decide) rfl) ?_
  have g11 := (shift_3C w1 p10 (w1 >>> 1)).trans g10
  have c11 := shift_c w1 p10 (w1 >>> 1)
  generalize nz ((p10 &&& ~~~CPU.FC) ||| (w1 &&& 1)) (w1 >>> 1) = p11 at g11 c11 ⊢
  refine one (ora_zp (b := 5) (n := 0xE404) (rom (by decide)) (irq g11) (B (by decide)) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xE402 (by decide) rfl) ?_
  rw [show (5 : UInt8).toUInt16 = 5 by decide, t5]
  generalize w1 >>> 1 ||| (0x0C + r 0x86) = w2 at ce ⊢
  have g12 := (nz_3C p11 w2).trans g11
  have c12 := (Reader.nz_c p11 w2).trans c11
  generalize nz p11 w2 = p12 at g12 c12 ⊢
  refine one (ror (n := 0xE405) (rom (by decide)) (irq g12) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xE404 (by decide) rfl) ?_
  rw [show p12 &&& CPU.FC = w1 &&& 1 from c12]
  generalize w2 >>> 1 ||| (w1 &&& 1) <<< 7 = w3 at ce ⊢
  have g13 := (shift_3C w2 p12 w3).trans g12
  generalize nz ((p12 &&& ~~~CPU.FC) ||| (w2 &&& 1)) w3 = p13 at g13 ⊢
  refine one (lsr (n := 0xE406) (rom (by decide)) (irq g13) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xE405 (by decide) rfl) ?_
  have g14 := (shift_3C w3 p13 (w3 >>> 1)).trans g13
  generalize nz ((p13 &&& ~~~CPU.FC) ||| (w3 &&& 1)) (w3 >>> 1) = p14 at g14 ⊢
  refine one (lsr (n := 0xE407) (rom (by decide)) (irq g14) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xE406 (by decide) rfl) ?_
  have g15 := (shift_3C (w3 >>> 1) p14 (w3 >>> 1 >>> 1)).trans g14
  generalize nz ((p14 &&& ~~~CPU.FC) ||| (w3 >>> 1 &&& 1)) (w3 >>> 1 >>> 1) = p15 at g15 ⊢
  refine one (lsr (n := 0xE408) (rom (by decide)) (irq g15) (B (by decide)) (by decide)) (quiet _ u3) (ok 0xE407 (by decide) rfl) ?_
  have g16 := (shift_3C (w3 >>> 1 >>> 1) p15 (w3 >>> 1 >>> 1 >>> 1)).trans g15
  generalize nz ((p15 &&& ~~~CPU.FC) ||| (w3 >>> 1 >>> 1 &&& 1)) (w3 >>> 1 >>> 1 >>> 1) = p16 at g16 ⊢
  rw [ce]
  refine one (jsr (b := 0xE1) (c := 0x9B) (n := 0x9BE1) (u := 0xE4) (v := 0x0A) (rom (by decide)) (irq g16) (B (by decide)) (B (by decide)) (B (by decide))
    (by decide) (by decide) (by decide) (by decide)) (quiet _ u3) (ok 0xE408 (by decide) rfl) ?_
  rw [show stack 0xF1 = 0x1F1 by decide, show stack (0xF1 - 1) = 0x1F0 by decide, show (0xF1 : UInt8) - 2 = 0xEF by decide]
  have e (i : UInt16) (h1 : i ≠ 0x1F0) (h2 : i ≠ 0x1F1) : upd (upd m3 0x1F1 0xE4) 0x1F0 0x0A i = m3 i := (upd_other _ _ _ _ h1).trans (upd_other _ _ _ _ h2)
  exact G g16 rfl (out (by decide) (out (by decide) u3)) ((e _ (by decide) (by decide)).trans t4) (upd_same _ _ _)
    ((upd_other _ _ _ _ (by decide)).trans (upd_same _ _ _)) ((e _ (by decide) (by decide)).trans t2) ((e _ (by decide) (by decide)).trans t3)
    ((e _ (by decide) (by decide)).trans t6)
end

#print axioms foot
end Smb.Level.Probe
