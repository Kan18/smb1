import Smb.Level.Play.Checks
import Smb.Level.Play.DescentData
import Smb.Level.Play.LoaderData
import Smb.Level.Play.PipeLoaderData

/-!
# The way down the bonus pipe: the area and the cuts of its frames

`descent` is the condition of play in 1-1's main area while Mario goes down the bonus pipe: `$0E = 3`, and the count `$6DE` is at
most `$30`. The text comes from `tools/sum/gen/area_descent.py`. A frame has four cuts: the pause test, the scroll, the count at
`$B20B` (`countJoint`) and the level loader.
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play
open Smb.Sim.Reader (nxt upd upd_same upd_other nz_4)

def descent : Area := .ofText descentText

/-- Cells that no frame of the descent writes: his size and status, and the digits of the game timer, which does not run. -/
def untouched : List UInt16 := [0x754, 0x756, 0x7F8, 0x7F9, 0x7FA]

/-- What a frame leaves alone between the cuts: where the screen and the loader are, the count, and `untouched`. -/
def going : Follow := { held := loading.held ++ 0x6DE :: untouched }

/-- `$B20B`: the count goes down, but not to 0. -/
def countCut (g : Global) : Cut where
  pc := 0xB20B
  pre b := b.p.sub (.set flags) && match known g b 0x6DE with | .set l => l.all (2 ≤ ·) | .top => false
  after b := [{ b with pc := 0xB20E, p := .set (flags.filter fun p => p &&& 2 == 0), cells := putC b.cells 0x6DE (mapVS g b 0x6DE (· - 1)) }]

def CountDown (r r' : Ram) : Prop := 2 ≤ r 0x6DE ∧ r' 0x6DE = r 0x6DE - 1 ∧ ∀ a, a ≠ 0x6DE → r' a = r a

/-- The count's values. -/
def countSet : VS := .set ((List.range 0x31).map Nat.toUInt8)
def countCells : Cells := [(0x6DE, countSet)]

theorem count_less {u : UInt8} (h : countSet.mem u = true) (two : 2 ≤ u) : countSet.mem (u - 1) = true := by
  have most := (small_mem (n := 0x31) (by decide)).1 h
  refine (small_mem (n := 0x31) (by decide)).2 ?_
  have := UInt8.le_iff_toNat_le.1 two
  have e2 : (2 : UInt8).toNat = 2 := rfl
  have e1 : (1 : UInt8).toNat = 1 := rfl
  rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by omega))]; omega

theorem clear_flags {p : UInt8} (h : p &&& 0x3C = 0x24) (z : p &&& 2 = 0) : (VS.set (flags.filter fun p => p &&& 2 == 0)).mem p = true := by
  have := flags_mem _ h
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at this ⊢
  exact List.mem_filter.2 ⟨this, by simpa using z⟩

def countCode : List (UInt16 × UInt8) := [(0xB20B, 0xCE), (0xB20C, 0xDE), (0xB20D, 6)]
theorem rom_count : countCode.all (fun q => Slice.rom q.1 == q.2 && decide (0x8000 ≤ q.1)) = true := by native_decide
theorem count_byte {s : Plain} (hc : Code Slice.rom s) {a : UInt16} {v : UInt8} (h : countCode.contains (a, v) = true) : s.prg (a &&& 0x7FFF) = v := by
  have k := List.all_eq_true.1 rom_count _ (by simpa using h)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  exact (hc _ k.2).trans k.1

open Ins Scroll in
def countJoint (A : Area) (hl : A.limitsOk = true) (hf : A.puts countCells = true) (hg : (gAt A.G 0x6DE).sub countSet = true) :
    Joint A where
  cut := countCut A.G
  eff := CountDown
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [countCut, Bool.and_eq_true] at hpre
    have two : 2 ≤ c.p.ram 0x6DE := by
      have k := known_mem hh 0x6DE
      have h2 := hpre.2
      revert k h2
      cases known A.G x 0x6DE with
      | top => intro _ h; cases h
      | set l => intro k h; simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at k; exact of_decide_eq_true (List.all_eq_true.1 h _ k)
    have less := count_less (VS.sub_sound hg (f.mem.glob 0x6DE)) two
    have B {a v} (h : countCode.contains (a, v) = true) := count_byte f.code (a := a) (v := v) h
    have fl : c.p.regs.p &&& 0x3C = 0x24 := mem_flags _ (VS.sub_sound hpre.1 hh.p)
    have is0 := is_at f hpc
    simp only [countCut] at is0
    refine one (dec_abs (b := 0xDE) (c := 6) (n := 0xB20E) (rom_at _ (by decide)) (irq fl) (B (by decide)) (B (by decide)) (B (by decide))
      (by decide) (by decide)) (f.mem.quiet hl) (at_ok (a := 0xB20B) rfl) ?_ c is0
    rw [show base 0xDE 6 = 0x6DE by decide]
    have n1 : c.p.ram 0x6DE - 1 ≠ 0 := by revert two; generalize c.p.ram 0x6DE = u; intro h; bv_decide
    have f3 := (nz_3C c.p.regs.p (c.p.ram 0x6DE - 1)).trans fl
    have z3 : nz c.p.regs.p (c.p.ram 0x6DE - 1) &&& 2 = 0 := (nz_2 _ _).2 n1
    have m2 : A.Mem (upd c.p.ram 0x6DE (c.p.ram 0x6DE - 1)) := f.mem.put1 hl hf (List.mem_singleton.2 rfl) less
    intro c' J
    have e9 : c'.p.ram 0x6DE = c.p.ram 0x6DE - 1 := by rw [J.ram, upd_same]
    have eo {i : UInt16} (h' : i ≠ 0x6DE) : c'.p.ram i = c.p.ram i := by rw [J.ram, upd_other _ _ _ _ h']
    have m' : A.Mem c'.p.ram := by rw [J.ram]; exact m2
    refine Thru.done J.bad (m'.quiet hl) ⟨⟨_, List.mem_singleton.2 rfl, fun i hi => by rw [J.prg]; exact f.code i hi, J.nmi, ?_, m'⟩,
      ⟨two, e9, fun a h' => eo h'⟩, fun a ha => eo (by revert a; decide)⟩
    exact ⟨by rw [J.regs], by rw [J.regs]; exact hh.sp, by rw [J.regs]; exact hh.a, by rw [J.regs]; exact hh.x, by rw [J.regs]; exact hh.y,
      by rw [J.regs]; exact clear_flags f3 z3, by rw [J.regs]; exact irq f3, J.bad,
      put_cells (fun d hd _ => hh.cells d hd) (fun i _ hn => eo hn) (by rw [e9]; exact mapVS_mem (f := (· - 1)) (known_mem hh 0x6DE)),
      m'.glob, fun _ _ => rfl⟩

end Smb.Level.Room
