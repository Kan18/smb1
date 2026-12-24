import Smb.Level.Play.LockKit
import Smb.Level.InsProbe

/-!
# The cuts of `$755`

`$755` is the place on the screen by which the scroll handler decides. Behind the enemies the game takes `$3AD` := `$86` - `$71C` (`relJoint`, the instructions `$F176` to `$F17C` with X = Y = 0)
and draws him; the draw starts with `$755` := `$3AD` (`seeJoint`, `$EFC0` and `$EFC3`). He is not drawn in every other frame while the timer `$79E` of an injury runs; `stillJoint` is the
timers' loop with `$79E` = 0. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
open Smb.Sim.Reader (nxt upd upd_same upd_other nz_4)
open Smb.Level.Room (lower)

def relCells : Cells := [(0x3AD, .top)]
def seeCells : Cells := [(0x755, .top)]

def relCut : Cut where
  pc := 0xF176
  pre b := b.p.sub (.set flags) && b.x.sub (.set [0]) && b.y.sub (.set [0])
  after b := [{ b with pc := 0xF17F, a := .top, p := .set flags, cells := b.cells.filter fun c => c.1 != 0x3AD }]
def seeCut : Cut where
  pc := 0xEFC0
  pre b := b.p.sub (.set flags)
  after b := [{ b with pc := 0xEFC6, a := .top, p := .set flags, cells := b.cells.filter fun c => c.1 != 0x755 }]

/-- His place on the screen. -/
def Related (r r' : Ram) : Prop := r' 0x3AD = r 0x86 - r 0x71C ∧ ∀ a, a ≠ 0x3AD → r' a = r a
/-- He is drawn there. -/
def Seen (r r' : Ram) : Prop := r' 0x755 = r 0x3AD ∧ ∀ a, a ≠ 0x755 → r' a = r a

def seeCode : List (UInt16 × UInt8) :=
  [(0xF176, 0xB5), (0xF177, 0x86), (0xF178, 0x38), (0xF179, 0xED), (0xF17A, 0x1C), (0xF17B, 7), (0xF17C, 0x99), (0xF17D, 0xAD), (0xF17E, 3),
   (0xEFC0, 0xAD), (0xEFC1, 0xAD), (0xEFC2, 3), (0xEFC3, 0x8D), (0xEFC4, 0x55), (0xEFC5, 7)]
theorem rom_see : seeCode.all (fun q => Slice.rom q.1 == q.2 && decide (0x8000 ≤ q.1)) = true := by native_decide
theorem see_byte {s : Plain} (hc : Code Slice.rom s) {a : UInt16} {v : UInt8} (h : seeCode.contains (a, v) = true) : s.prg (a &&& 0x7FFF) = v := by
  have k := List.all_eq_true.1 rom_see _ (by simpa using h)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  exact (hc _ k.2).trans k.1

section
open Ins Smb.Sim.Reader
set_option maxRecDepth 20000
variable {prg : Ram} {pc : UInt16} (r : Rom pc) {a x y s p : UInt8} {m : Ram} (hi : p &&& 4 ≠ 0)
include r hi
theorem sbc_abs {b c : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xED) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) (hr : base b c < 0x800) {n : UInt16} (hn : pc + 3 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, (aluFn 7 a (m (base b c)) p).1, x, y, s, (aluFn 7 a (m (base b c)) p).2⟩, m) := by
  subst hn
  have e1 : base b c < 0x2000 := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e2 : base b c &&& 0x7FF = base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e3 : ¬ 0x2000 ≤ base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  ins1 [h0, h1, h2, e1, e2, e3]
/-- Absolute with Y = 0. -/
theorem sta_absy0 {b c : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x99) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) (hr : base b c < 0x800) {n : UInt16} (hn : pc + 3 = n) :
    nxt prg ⟨pc, a, x, 0, s, p⟩ m = some (⟨n, a, x, 0, s, p⟩, upd m (base b c) a) := by
  subst hn
  have e1 : base b c < 0x2000 := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e2 : base b c &&& 0x7FF = base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e3 : ¬ 0x2000 ≤ base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e4 : 7936 < base b c → 32768 ≤ base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  ins1 [h0, h1, h2, e1, e2, e3]
  exact e4
end

open Ins Scroll in
def relJoint (A : Area) (hl : A.limitsOk = true) (hf : A.puts relCells = true) : Joint A where
  cut := relCut
  eff := Related
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [relCut, Bool.and_eq_true] at hpre
    obtain ⟨⟨hp, hx⟩, hy⟩ := hpre
    have B {a v} (h : seeCode.contains (a, v) = true) := see_byte f.code (a := a) (v := v) h
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound hp hh.p)
    have x0 : c.p.regs.x = 0 := by simpa [VS.mem] using VS.sub_sound hx hh.x
    have y0 : c.p.regs.y = 0 := by simpa [VS.mem] using VS.sub_sound hy hh.y
    have hx' := hh.x
    have hy' := hh.y
    rw [x0] at hx'; rw [y0] at hy'
    have is0 := is_at f hpc
    simp only [relCut, x0, y0] at is0
    revert is0
    generalize c.p.regs.a = a0
    generalize c.p.regs.p = p0 at fl
    intro is0
    refine one (lda_zp0 (b := 0x86) (n := 0xF178) (rom_at _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (by decide)) (f.mem.quiet hl)
      (at_ok (a := 0xF176) rfl) ?_ c is0
    rw [show (0x86 : UInt8).toUInt16 = 0x86 by decide]
    have f1 : nz p0 (c.p.ram 0x86) &&& 0x3C = 0x24 := (nz_3C _ _).trans fl
    generalize nz p0 (c.p.ram 0x86) = p1 at f1
    refine one (sec (n := 0xF179) (rom_at _ (by decide)) (irq f1) (B (by decide)) (by decide)) (f.mem.quiet hl) (at_ok (a := 0xF178) rfl) ?_
    have f2 : (p1 ||| 1) &&& 0x3C = 0x24 := by bv_decide
    have o2 : (p1 ||| 1) &&& 1 = 1 := by bv_decide
    generalize p1 ||| 1 = p2 at f2 o2
    refine one (sbc_abs (b := 0x1C) (c := 7) (n := 0xF17C) (rom_at _ (by decide)) (irq f2) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      (f.mem.quiet hl) (at_ok (a := 0xF179) rfl) ?_
    rw [show base 0x1C 7 = 0x71C by decide, sbc_val _ _ _ o2]
    have f3 : (aluFn 7 (c.p.ram 0x86) (c.p.ram 0x71C) p2).2 &&& 0x3C = 0x24 := (sbc_3C _ _ _).trans f2
    generalize (aluFn 7 (c.p.ram 0x86) (c.p.ram 0x71C) p2).2 = p3 at f3
    refine one (sta_absy0 (b := 0xAD) (c := 3) (n := 0xF17F) (rom_at _ (by decide)) (irq f3) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      (f.mem.quiet hl) (at_ok (a := 0xF17C) rfl) ?_
    rw [show base 0xAD 3 = 0x3AD by decide]
    have m1 : A.Mem (upd c.p.ram 0x3AD (c.p.ram 0x86 - c.p.ram 0x71C)) := f.mem.put1 hl hf (v := .top) (by simp [relCells]) rfl
    have s1 : upd c.p.ram 0x3AD (c.p.ram 0x86 - c.p.ram 0x71C) 0x3AD = c.p.ram 0x86 - c.p.ram 0x71C := upd_same _ _ _
    have o1 {i : UInt16} (h : i ≠ 0x3AD) : upd c.p.ram 0x3AD (c.p.ram 0x86 - c.p.ram 0x71C) i = c.p.ram i := upd_other _ _ _ _ h
    generalize upd c.p.ram 0x3AD (c.p.ram 0x86 - c.p.ram 0x71C) = r1 at m1 s1 o1
    intro c' J
    have m' : A.Mem c'.p.ram := by rw [J.ram]; exact m1
    have eo {i : UInt16} (h1 : i ≠ 0x3AD) : c'.p.ram i = c.p.ram i := by rw [J.ram, o1 h1]
    refine Thru.done J.bad (m'.quiet hl) ⟨⟨_, List.mem_singleton.2 rfl, fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, m'⟩,
      ⟨by rw [J.ram, s1], fun a h => eo h⟩, fun a ha => eo (by revert a; decide)⟩
    refine ⟨by rw [J.regs], by rw [J.regs]; exact hh.sp, rfl, by rw [J.regs]; exact hx', by rw [J.regs]; exact hy',
      by rw [J.regs]; exact flags_mem _ f3, by rw [J.regs]; exact irq f3, J.bad, fun d hd => ?_, m'.glob, fun _ _ => rfl⟩
    obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
    rw [eo (by simpa using hn)]; exact hh.cells d hd

open Ins Scroll in
def seeJoint (A : Area) (hl : A.limitsOk = true) (hf : A.puts seeCells = true) : Joint A where
  cut := seeCut
  eff := Seen
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [seeCut] at hpre
    have B {a v} (h : seeCode.contains (a, v) = true) := see_byte f.code (a := a) (v := v) h
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound hpre hh.p)
    have is0 := is_at f hpc
    simp only [seeCut] at is0
    revert is0
    generalize c.p.regs.a = a0
    generalize c.p.regs.p = p0 at fl
    intro is0
    refine one (lda_abs (b := 0xAD) (c := 3) (n := 0xEFC3) (rom_at _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      (f.mem.quiet hl) (at_ok (a := 0xEFC0) rfl) ?_ c is0
    rw [show base 0xAD 3 = 0x3AD by decide]
    have f1 : nz p0 (c.p.ram 0x3AD) &&& 0x3C = 0x24 := (nz_3C _ _).trans fl
    refine one (sta_abs (b := 0x55) (c := 7) (n := 0xEFC6) (rom_at _ (by decide)) (irq f1) (B (by decide)) (B (by decide)) (B (by decide)) (by decide) (by decide))
      (f.mem.quiet hl) (at_ok (a := 0xEFC3) rfl) ?_
    rw [show base 0x55 7 = 0x755 by decide]
    have m1 : A.Mem (upd c.p.ram 0x755 (c.p.ram 0x3AD)) := f.mem.put1 hl hf (v := .top) (by simp [seeCells]) rfl
    have s1 : upd c.p.ram 0x755 (c.p.ram 0x3AD) 0x755 = c.p.ram 0x3AD := upd_same _ _ _
    have o1 {i : UInt16} (h : i ≠ 0x755) : upd c.p.ram 0x755 (c.p.ram 0x3AD) i = c.p.ram i := upd_other _ _ _ _ h
    generalize upd c.p.ram 0x755 (c.p.ram 0x3AD) = r1 at m1 s1 o1
    intro c' J
    have m' : A.Mem c'.p.ram := by rw [J.ram]; exact m1
    have eo {i : UInt16} (h1 : i ≠ 0x755) : c'.p.ram i = c.p.ram i := by rw [J.ram, o1 h1]
    refine Thru.done J.bad (m'.quiet hl) ⟨⟨_, List.mem_singleton.2 rfl, fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, m'⟩,
      ⟨by rw [J.ram, s1], fun a h => eo h⟩, fun a ha => eo (by revert a; decide)⟩
    refine ⟨by rw [J.regs], by rw [J.regs]; exact hh.sp, rfl, by rw [J.regs]; exact hh.x, by rw [J.regs]; exact hh.y,
      by rw [J.regs]; exact flags_mem _ f1, by rw [J.regs]; exact irq f1, J.bad, fun d hd => ?_, m'.glob, fun _ _ => rfl⟩
    obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
    rw [eo (by simpa using hn)]; exact hh.cells d hd

/-! ## The timers' loop -/

def stillCases : List (Cells × Cells) := allBytes.map fun u => ([(0x785, .set [u]), (0x79E, .set [0])], [(0x785, .set [lower u]), (0x79E, .set [0])])
def stillHints : String := coolHints ++ "track 79e\n"

/-- `coolJoint` while `$79E` is 0. -/
def stillJoint (A : Area) (hp : A.casesOk stillHints 0x8100 0x8119 0xFC clockRanges stillCases = true) : Joint A where
  cut := { timersCut with after := fun b => (timersCut.after b).map fun y => { y with cells := y.cells ++ [(0x79E, .set [0])] } }
  eff := Cooled
  need r := r 0x79E = 0
  sound := by
    intro x c hpc hpre f z
    have hh := f.hold
    simp only [timersCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpre
    refine (((Area.casesAt hp (List.mem_map.2 ⟨c.p.ram 0x785, Play.mem_allBytes _, rfl⟩) ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
      (mem_flags _ (VS.sub_sound h2 hh.p)) (fun d hd => ?_) f.mem).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha)).mono ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simp [VS.mem]
      · simp [VS.mem, z]
    rintro c' ⟨q, k⟩
    have k1 : c'.p.ram 0x785 = lower (c.p.ram 0x785) := by simpa [VS.mem] using k (0x785, .set [lower (c.p.ram 0x785)]) (by simp)
    have k2 := k (0x79E, .set [0]) (by simp)
    have ft := past_fit f h1 h3 q fun d hd => absurd hd List.not_mem_nil
    refine ⟨⟨_, List.mem_map.2 ⟨_, List.mem_singleton.2 rfl, rfl⟩, ft.code, ft.ctrl, { ft.hold with cells := fun d hd => ?_ }, ft.mem⟩, ⟨k1, q.same⟩,
      fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩
    rcases List.mem_append.1 hd with hd | hd
    · exact ft.hold.cells d hd
    · rw [List.mem_singleton.1 hd]; exact k2

#print axioms relJoint
#print axioms seeJoint
end Smb.Level.Play
