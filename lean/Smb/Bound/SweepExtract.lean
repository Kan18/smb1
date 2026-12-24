import Smb.Bound.SweepArea
import Smb.Bound.SweepFence

/-!
# Recovering sparse facts at a physical cut

The admissions are independent of the input byte, elapsed wall time and
simulation path. A test need not succeed on rows where normal control is
impossible, but a passing test must cover every row that can realize it.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level

def Has (r : Ram) (l : Layout) : Prop :=
  ∀ cell ∈ l, r cell.1 = cell.2

theorem Fits.exactly {s : Node} {p : Plain} (h : Fits s p) {cells : Layout}
    (test : Sweep.exactly s cells = true) : Has p.ram cells :=
  fun cell mem => h.byte (List.all_eq_true.mp test cell mem)

theorem Has.atByte {r : Ram} {cells : Layout} (h : Has r cells) (i : UInt16) (v : UInt8)
    (m : (i,v) ∈ cells) : r i = v := h (i,v) m

theorem Fits.maskFits {s : Node} {p : Plain} (h : Fits s p) {g : Global}
    (test : Sweep.maskFits s g = true) : ∀ a, (gAt g a).mem (p.ram a) = true := by
  intro i
  by_cases hi : i.toNat < g.size
  · have m := List.all_eq_true.mp test i.toNat (List.mem_range.mpr hi)
    rw [show i.toNat.toUInt16 = i from UInt16.ofNat_toNat] at m
    exact VS.sub_sound m (h.glob i)
  · simp [gAt,Array.getD,hi,VS.mem]

structure FrameEntry (p : Plain) : Prop where
  pc : p.regs.pc = 0x8082
  sp : p.regs.s = 0xFC
  saved : p.ram 0x1FD = 0xA5
  lo : p.ram 0x1FE = 0x57
  hi : p.ram 0x1FF = 0x80
  ctrl : p.ram 0x778 < 0x80

theorem Fits.frameMask {s : Node} {p : Plain} (h : Fits s p)
    (test : Sweep.frameMask s = true) : FrameEntry p := by
  simp only [Sweep.frameMask,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨⟨pc,sp⟩,cells⟩,ctrl⟩ := test
  have saved := h.exactly cells
  refine ⟨h.pc.trans pc,h.sp.trans sp,saved.atByte _ _ (by decide),
    saved.atByte _ _ (by decide),saved.atByte _ _ (by decide),?_⟩
  have less := VS.sub_sound ctrl (h.glob _)
  simp only [VS.mem,List.contains_eq_mem,decide_eq_true_eq,List.mem_map,List.mem_range] at less
  obtain ⟨i,bound,e⟩ := less
  rw [← e,UInt8.lt_iff_toNat_lt]
  simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (show i < 256 by omega)]
  exact bound

theorem Admitted.on_control {l : List Node} {c : Plan.Core}
    (a : Admitted l c) (hit : control c.p.ram) {test : Node → Bool}
    (passed : l.all (whenControl test) = true) :
    ∃ s, Fits s c.p ∧ test s = true := by
  obtain ⟨_,_,s,hs,fit⟩ := a
  refine ⟨s,fit,?_⟩
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp passed s hs)).resolve_left
    fun z => preControl_sound s c fit z hit

#print axioms Fits.frameMask
#print axioms Admitted.on_control
end Smb.Bound.Sweep
