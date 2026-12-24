import Smb.Level.Play.Stages

/-!
# The cut where Mario starts down a pipe

`HandlePipeEntry` has found both tiles of the pipe's top and the Down button. From `$DEFA` it sets the count `$6DE` to `$30` and
`$0E` to 3, and that is all up to `$DF03` (`sinkJoint`). So wherever `$0E` is 3 the count is known, and the solver keeps the frames
in which he starts down apart from the others. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
open Smb.Sim.Reader (nxt upd upd_same upd_other nz_4)

def sinkCells : Cells := [(0x6DE, .set [0x30]), (0x0E, .set [3])]

def sinkCut : Cut where
  pc := 0xDEFA
  pre b := b.p.sub (.set flags)
  after b := [{ b with pc := 0xDF03, a := .set [3], p := .set flags, cells := putC (putC b.cells 0x6DE (.set [0x30])) 0x0E (.set [3]) }]
  root := 0xF5

/-- He starts down. -/
def Sunk (r r' : Ram) : Prop := r' 0x0E = 3 ∧ r' 0x6DE = 0x30 ∧ ∀ a, a ≠ 0x0E → a ≠ 0x6DE → r' a = r a

def sinkCode : List (UInt16 × UInt8) :=
  [(0xDEFA, 0xA9), (0xDEFB, 0x30), (0xDEFC, 0x8D), (0xDEFD, 0xDE), (0xDEFE, 6), (0xDEFF, 0xA9), (0xDF00, 3), (0xDF01, 0x85), (0xDF02, 0x0E)]
theorem rom_sink : sinkCode.all (fun q => Slice.rom q.1 == q.2 && decide (0x8000 ≤ q.1)) = true := by native_decide
theorem sink_byte {s : Plain} (hc : Code Slice.rom s) {a : UInt16} {v : UInt8} (h : sinkCode.contains (a, v) = true) : s.prg (a &&& 0x7FFF) = v := by
  have k := List.all_eq_true.1 rom_sink _ (by simpa using h)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  exact (hc _ k.2).trans k.1

open Ins Scroll in
def sinkJoint (A : Area) (hl : A.limitsOk = true) (hf : A.puts sinkCells = true) : Joint A where
  cut := sinkCut
  eff := Sunk
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [sinkCut] at hpre
    have B {a v} (h : sinkCode.contains (a, v) = true) := sink_byte f.code (a := a) (v := v) h
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound hpre hh.p)
    have is0 := is_at f hpc
    simp only [sinkCut] at is0
    revert is0
    generalize c.p.regs.a = a0
    generalize c.p.regs.p = p0 at fl
    intro is0
    refine one (lda_imm (b := 0x30) (n := 0xDEFC) (rom_at _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (by decide)) (f.mem.quiet hl)
      (at_ok (a := 0xDEFA) rfl) ?_ c is0
    have f1 : nz p0 0x30 &&& 0x3C = 0x24 := (nz_3C _ _).trans fl
    refine one (sta_abs (b := 0xDE) (c := 6) (n := 0xDEFF) (rom_at _ (by decide)) (irq f1) (B (by decide)) (B (by decide)) (B (by decide)) (by decide)
      (by decide)) (f.mem.quiet hl) (at_ok (a := 0xDEFC) rfl) ?_
    rw [show base 0xDE 6 = 0x6DE by decide]
    have m1 : A.Mem (upd c.p.ram 0x6DE 0x30) := f.mem.put1 hl hf (v := .set [0x30]) (by simp [sinkCells]) (by decide)
    have s1 : upd c.p.ram 0x6DE 0x30 0x6DE = 0x30 := upd_same _ _ _
    have o1 {i : UInt16} (h : i ≠ 0x6DE) : upd c.p.ram 0x6DE 0x30 i = c.p.ram i := upd_other _ _ _ _ h
    generalize upd c.p.ram 0x6DE 0x30 = r1 at m1 s1 o1
    refine one (lda_imm (b := 3) (n := 0xDF01) (rom_at _ (by decide)) (irq f1) (B (by decide)) (B (by decide)) (by decide)) (m1.quiet hl)
      (at_ok (a := 0xDEFF) rfl) ?_
    have f2 : nz (nz p0 0x30) 3 &&& 0x3C = 0x24 := (nz_3C _ _).trans f1
    refine one (sta_zp (b := 0x0E) (n := 0xDF03) (rom_at _ (by decide)) (irq f2) (B (by decide)) (B (by decide)) (by decide)) (m1.quiet hl)
      (at_ok (a := 0xDF01) rfl) ?_
    rw [show (0x0E : UInt8).toUInt16 = 0x0E by decide]
    have m2 : A.Mem (upd r1 0x0E 3) := m1.put1 hl hf (v := .set [3]) (by simp [sinkCells]) (by decide)
    have s2 : upd r1 0x0E 3 0x0E = 3 := upd_same _ _ _
    have o2 {i : UInt16} (h : i ≠ 0x0E) : upd r1 0x0E 3 i = r1 i := upd_other _ _ _ _ h
    generalize upd r1 0x0E 3 = r2 at m2 s2 o2
    intro c' J
    have m' : A.Mem c'.p.ram := by rw [J.ram]; exact m2
    have eE : c'.p.ram 0x0E = 3 := by rw [J.ram, s2]
    have eD : c'.p.ram 0x6DE = 0x30 := by rw [J.ram, o2 (by decide), s1]
    have eo {i : UInt16} (h1 : i ≠ 0x0E) (h2 : i ≠ 0x6DE) : c'.p.ram i = c.p.ram i := by rw [J.ram, o2 h1, o1 h2]
    refine Thru.done J.bad (m'.quiet hl) ⟨⟨_, List.mem_singleton.2 rfl, fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, m'⟩,
      ⟨eE, eD, fun a h1 h2 => eo h1 h2⟩, fun a ha => eo (by revert a; decide) (by revert a; decide)⟩
    refine ⟨by rw [J.regs], by rw [J.regs]; exact hh.sp, by rw [J.regs]; simp [VS.mem], by rw [J.regs]; exact hh.x, by rw [J.regs]; exact hh.y,
      by rw [J.regs]; exact flags_mem _ f2, by rw [J.regs]; exact irq f2, J.bad, ?_, m'.glob, fun _ _ => rfl⟩
    refine put_cells (r := c'.p.ram) (fun d hd h1 => ?_) (fun _ _ _ => rfl) (by rw [eE]; decide)
    rcases mem_set hd with rfl | hd
    · show (VS.set [0x30]).mem (c'.p.ram 0x6DE) = true
      rw [eD]; decide
    obtain ⟨hd, h2⟩ := List.mem_filter.1 hd
    rw [eo h1 (by simpa using h2)]; exact hh.cells d hd

#print axioms sinkJoint
end Smb.Level.Play
