import Smb.Level.Play.Sink

/-!
# The cut below the screen

`PlayerHole`, `$B179`: if `$B5` is 2 to 129 he is below the screen, and `$723` is set to 1; else his part of the frame ends at `$B1BA`. `holeJoint` is this piece up to `$B184` or `$B1BA`.
So wherever `$723` was set there, `$B5` is at least 2. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
open Smb.Sim.Reader (nxt upd upd_same upd_other nz_4)

def holeCells : Cells := [(0x723, .set [1])]

def holeCut : Cut where
  pc := 0xB179
  pre b := b.p.sub (.set flags)
  after b := [{ b with pc := 0xB1BA, a := .top, p := .set flags },
    { b with pc := 0xB184, a := .top, x := .set [1], p := .set flags, cells := putC b.cells 0x723 (.set [1]) }]

/-- `$723` is set only below the screen, and nothing else changes. -/
def Holed (r r' : Ram) : Prop := (∀ a, a ≠ 0x723 → r' a = r a) ∧ (r' 0x723 = r 0x723 ∨ r' 0x723 = 1 ∧ 2 ≤ r 0xB5)

def holeCode : List (UInt16 × UInt8) :=
  [(0xB179, 0xA5), (0xB17A, 0xB5), (0xB17B, 0xC9), (0xB17C, 2), (0xB17D, 0x30), (0xB17E, 0x3B), (0xB17F, 0xA2), (0xB180, 1), (0xB181, 0x8E), (0xB182, 0x23), (0xB183, 7)]
theorem rom_hole : holeCode.all (fun q => Slice.rom q.1 == q.2 && decide (0x8000 ≤ q.1)) = true := by native_decide
theorem hole_byte {s : Plain} (hc : Code Slice.rom s) {a : UInt16} {v : UInt8} (h : holeCode.contains (a, v) = true) : s.prg (a &&& 0x7FFF) = v := by
  have k := List.all_eq_true.1 rom_hole _ (by simpa using h)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  exact (hc _ k.2).trans k.1

/-- `cmp #2`: the flags. -/
theorem cmp_two (u p : UInt8) (h : p &&& 0x3C = 0x24) : (aluFn 6 u 2 p).2 &&& 0x3C = 0x24 ∧ ((aluFn 6 u 2 p).2 &&& 0x80 = 0 → 2 ≤ u) :=
  ⟨(Ins.cmp_3C _ _ _).trans h, by rw [Ins.cmp_n]; bv_decide⟩

open Ins Smb.Sim.Reader in
set_option maxRecDepth 20000 in
theorem stx_abs {prg : Ram} {pc : UInt16} (r : Rom pc) {a x y s p : UInt8} {m : Ram} (hi : p &&& 4 ≠ 0) {b c : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x8E) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) (hr : base b c < 0x800) {n : UInt16} (hn : pc + 3 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s, p⟩, upd m (base b c) x) := by
  subst hn
  have e1 : base b c < 0x2000 := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e2 : base b c &&& 0x7FF = base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e3 : ¬ 0x2000 ≤ base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  ins1 [h0, h1, h2, e1, e2, e3]

open Ins Scroll in
def holeJoint (A : Area) (hl : A.limitsOk = true) (hf : A.puts holeCells = true) : Joint A where
  cut := holeCut
  eff := Holed
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [holeCut] at hpre
    have B {a v} (h : holeCode.contains (a, v) = true) := hole_byte f.code (a := a) (v := v) h
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound hpre hh.p)
    have is0 := is_at f hpc
    simp only [holeCut] at is0
    revert is0
    generalize c.p.regs.a = a0
    generalize c.p.regs.p = p0 at fl
    intro is0
    refine one (lda_zp (b := 0xB5) (n := 0xB17B) (rom_at _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (by decide)) (f.mem.quiet hl)
      (at_ok (a := 0xB179) rfl) ?_ c is0
    rw [show (0xB5 : UInt8).toUInt16 = 0xB5 by decide]
    have f1 : nz p0 (c.p.ram 0xB5) &&& 0x3C = 0x24 := (nz_3C _ _).trans fl
    generalize nz p0 (c.p.ram 0xB5) = p1 at f1
    refine one (cmp_imm (b := 2) (n := 0xB17D) (rom_at _ (by decide)) (irq f1) (B (by decide)) (B (by decide)) (by decide)) (f.mem.quiet hl)
      (at_ok (a := 0xB17B) rfl) ?_
    obtain ⟨f2, low⟩ := cmp_two (c.p.ram 0xB5) p1 f1
    generalize (aluFn 6 (c.p.ram 0xB5) 2 p1).2 = p2 at f2 low
    refine one (bmi (b := 0x3B) (n := 0xB17F) (t := 0xB1BA) (rom_at _ (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide) (by decide) (by decide))
      (f.mem.quiet hl) (at_ok (a := 0xB17D) rfl) ?_
    by_cases hb : p2 &&& 0x80 = 0
    · rw [ite_eq_right (by simpa using hb)]
      refine one (ldx_imm (b := 1) (n := 0xB181) (rom_at _ (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide)) (f.mem.quiet hl)
        (at_ok (a := 0xB17F) rfl) ?_
      have f3 : nz p2 1 &&& 0x3C = 0x24 := (nz_3C _ _).trans f2
      refine one (stx_abs (b := 0x23) (c := 7) (n := 0xB184) (rom_at _ (by decide)) (irq f3) (B (by decide)) (B (by decide)) (B (by decide)) (by decide)
        (by decide)) (f.mem.quiet hl) (at_ok (a := 0xB181) rfl) ?_
      rw [show base 0x23 7 = 0x723 by decide]
      have m1 : A.Mem (upd c.p.ram 0x723 1) := f.mem.put1 hl hf (v := .set [1]) (by simp [holeCells]) (by decide)
      have s1 : upd c.p.ram 0x723 1 0x723 = 1 := upd_same _ _ _
      have o1 {i : UInt16} (h : i ≠ 0x723) : upd c.p.ram 0x723 1 i = c.p.ram i := upd_other _ _ _ _ h
      generalize upd c.p.ram 0x723 1 = r1 at m1 s1 o1
      intro c' J
      have m' : A.Mem c'.p.ram := by rw [J.ram]; exact m1
      have eo {i : UInt16} (h1 : i ≠ 0x723) : c'.p.ram i = c.p.ram i := by rw [J.ram, o1 h1]
      have e1 : c'.p.ram 0x723 = 1 := by rw [J.ram, s1]
      refine Thru.done J.bad (m'.quiet hl) ⟨⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, m'⟩,
        ⟨fun a h => eo h, .inr ⟨e1, low hb⟩⟩, fun a ha => eo (by revert a; decide)⟩
      refine ⟨by rw [J.regs], by rw [J.regs]; exact hh.sp, rfl, by rw [J.regs]; simp [VS.mem], by rw [J.regs]; exact hh.y,
        by rw [J.regs]; exact flags_mem _ f3, by rw [J.regs]; exact irq f3, J.bad, ?_, m'.glob, fun _ _ => rfl⟩
      exact put_cells (r := c'.p.ram) (fun d hd h1 => by rw [eo h1]; exact hh.cells d hd) (fun _ _ _ => rfl) (by rw [e1]; decide)
    · rw [ite_eq_left hb]
      intro c' J
      have m' : A.Mem c'.p.ram := by rw [J.ram]; exact f.mem
      have eo (i : UInt16) : c'.p.ram i = c.p.ram i := by rw [J.ram]
      refine Thru.done J.bad (m'.quiet hl) ⟨⟨_, List.mem_cons_self, fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, m'⟩,
        ⟨fun a _ => eo a, .inl (eo _)⟩, fun a _ => eo a⟩
      exact ⟨by rw [J.regs], by rw [J.regs]; exact hh.sp, rfl, by rw [J.regs]; exact hh.x, by rw [J.regs]; exact hh.y,
        by rw [J.regs]; exact flags_mem _ f2, by rw [J.regs]; exact irq f2, J.bad, fun d hd => by rw [eo]; exact hh.cells d hd, m'.glob, fun _ _ => rfl⟩

#print axioms holeJoint
end Smb.Level.Play
