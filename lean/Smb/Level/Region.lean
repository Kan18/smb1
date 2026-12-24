import Smb.Level.Thru
import Smb.Abs.Config

/-!
# Regions of the handler, as text

`Smb.Abs.Config` computes a box table from a text description of a region: where it starts and ends,
what is known of RAM there, which cells it must not write. `Region.ok` is the whole check of one
region on a machine with any device, with its exits inside the entry boxes of the regions that
follow. `Thru.of_region` is the segment it proves. A level's frame is a chain of such regions, and
its proof is a chain of `Thru.bind`s.

Bounds on RAM are used in two ways. `Within g r` are the bounds that hold all through a region (its
globals). `Holds`' cells are facts at one program counter.
-/
namespace Smb.Level
open Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach

/-- RAM within a region's global bounds. -/
def Within (g : Global) (r : Ram) : Prop := ∀ i, (gAt g i).mem (r i) = true

/-- The registers, the flags and the local cells of a box. The rest of `Holds` is about the region. -/
structure InBox (b : Box) (c : Plan.Core) : Prop where
  pc : c.p.regs.pc = b.pc
  sp : c.p.regs.s = b.s
  a : b.a.mem c.p.regs.a = true
  x : b.x.mem c.p.regs.x = true
  y : b.y.mem c.p.regs.y = true
  p : b.p.mem c.p.regs.p = true
  cells : ∀ d ∈ b.cells, d.2.mem (c.p.ram d.1) = true

/-- What every state inside the handler has, wherever it is. -/
structure Live (c : Plan.Core) : Prop where
  code : Code romB c.p
  bad : c.p.bad = false
  i : c.p.regs.p &&& 4 ≠ 0
  off : c.ctrl &&& 0x80 = 0

namespace Region

/-- The table of a region under the bounds `g`. -/
def table (c : Config.C) (g : Global) : Table := c.tableWith g Smb.prg

/-- The region's table is closed and regular and holds its entry boxes; and every box at an exit
lies in an entry box of what follows there. An exit without a follower is not reached. -/
def ok (V : List UInt16) (c : Config.C) (g : Global) (next : List (UInt16 × List Box)) : Bool :=
  let T := table c g
  regionOk V c.exitFn c.protFn g T && c.entries.all (entryIn g T) &&
  c.exit.all fun pc => (T.at pc).all fun b => next.any fun n => n.1 == pc && n.2.any (Box.le g b)

end Region

theorem Live.at {c : Plan.Core} {b : Box} (h : Live c) (hb : InBox b c) : At b.pc b.s c :=
  ⟨hb.pc, h.code, h.bad, h.i, h.off, hb.sp⟩

theorem Live.of_at {pc : UInt16} {s : UInt8} {c : Plan.Core} (h : At pc s c) : Live c :=
  ⟨h.code, h.bad, h.i, h.nmiOff⟩

/-- How a region run from `c` ends at `c'`. -/
structure Out (cfg : Config.C) (g : Global) (next : List (UInt16 × List Box)) (c c' : Plan.Core) : Prop where
  live : Live c'
  within : Within g c'.p.ram
  frame : ∀ i, cfg.protFn i = true → c'.p.ram i = c.p.ram i
  next : ∃ n ∈ next, c'.p.regs.pc = n.1 ∧ ∃ b ∈ n.2, InBox b c'
  exit : Exit cfg.exitFn cfg.protFn g (Region.table cfg g) c c'

theorem inBox_of_holds {prot : UInt16 → Bool} {g : Global} {r : Ram} {b : Box} {c : Plan.Core}
    (h : Holds prot g r b c.p) : InBox b c := ⟨h.pc, h.sp, h.a, h.x, h.y, h.p, h.cells⟩

/-- **A segment from a region's check.** -/
theorem Thru.of_region {S : Spec} {V : List UInt16} {cfg : Config.C} {g : Global} {next : List (UInt16 × List Box)} {c : Plan.Core} {e : Box}
    (hok : Region.ok V cfg g next = true) (he : e ∈ cfg.entries) (live : Live c) (within : Within g c.p.ram)
    (inb : InBox e c)
    (lim : ∀ r : Ram, (∀ i, cfg.protFn i = true → r i = c.p.ram i) → S.ok r = true → AssumedOk g r)
    (quiet : ∀ r : Ram, (∀ i, cfg.protFn i = true → r i = c.p.ram i) → S.out r = false) :
    Thru S V c (Out cfg g next c) := by
  simp only [Region.ok, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  have hold : Holds cfg.protFn g c.p.ram e c.p :=
    { pc := inb.pc, sp := inb.sp, a := inb.a, x := inb.x, y := inb.y, p := inb.p, i := live.i, bad := live.bad,
      cells := inb.cells, glob := within, frame := fun _ _ => rfl }
  refine (Thru.of_table h1 (List.all_eq_true.mp h2 e he) live.code live.off hold lim quiet).mono fun c' x => ?_
  obtain ⟨b, hb, hh⟩ := x.box
  refine ⟨⟨x.code, hh.bad, hh.i, x.off⟩, hh.glob, hh.frame, ?_, x⟩
  have hp : c'.p.regs.pc ∈ cfg.exit := by simpa [Config.C.exitFn] using x.pc
  have := List.all_eq_true.mp (List.all_eq_true.mp h3 _ hp) b hb
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨n, hn, hpc, d, hd, hle⟩ := this
  exact ⟨n, hn, hpc.symm, d, hd, inBox_of_holds (Slice.holds_le hle hh)⟩

/-- The followers of an exit, when there is one. -/
theorem Out.box {cfg : Config.C} {g : Global} {pc : UInt16} {bs : List Box} {c c' : Plan.Core}
    (h : Out cfg g [(pc, bs)] c c') : ∃ b ∈ bs, InBox b c' := by
  obtain ⟨n, hn, _, hb⟩ := h.next
  rw [List.mem_singleton] at hn
  subst hn; exact hb

#print axioms Thru.of_region
end Smb.Level
