import Smb.Bound.SweepExtract
import Smb.Level.Play.Handler

/-!
# From masks to the existing area predicate

This is a linker; there is no second definition of correct play. The
result is an `Entry A.Between` for the same CPU and the same RAM, including
the tied loader rows, the two buffers and the interrupt stack.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Play Smb.Sum

theorem Fits.tie {s : Node} {p : Plain} {t : Tie} (h : Fits s p)
    (ck : ties s t = true) : RelOk t p.ram := by
  obtain ⟨row,buf⟩ := Bool.and_eq_true_iff.mp ck
  obtain ⟨r,mem,cells⟩ := List.any_eq_true.mp row
  refine ⟨⟨r,mem,fun c hc => VS.sub_sound (List.all_eq_true.mp cells c hc) (h.glob _)⟩,?_⟩
  intro fresh
  simp only [fresh,Bool.not_true,Bool.false_or,Bool.and_eq_true] at buf
  have b1 := bufFresh_sound buf.1 h
  have b2 := bufFresh_sound buf.2 h
  exact ⟨b1,_,b2.1,b2.2,Or.inr rfl⟩

theorem Fits.entry {s : Node} {c : Plan.Core} {A : Area}
    (h : Fits s c.p) (code : Code cart c.p) (flags : Aligned c)
    (check : areaMask s A.G A.rels A.world A.level = true) :
    Entry A.Between c := by
  simp only [areaMask,Bool.and_eq_true,Bool.or_eq_true] at check
  obtain ⟨⟨⟨⟨fr,mode⟩,two⟩,gl⟩,rels⟩ := check
  have reg := h.frameMask fr
  have base := h.exactly mode
  refine ⟨reg.pc,reg.sp,h.bad,h.i,code,
    ⟨⟨by rw [reg.saved]; decide,reg.lo,reg.hi⟩,reg.ctrl⟩,
    by rw [show c.p.regs.p = c.p.ram 0x1FD from flags],
    ⟨⟨?_,h.maskFits gl,?_⟩,two.imp h.byte h.byte,by rw [reg.saved]; decide⟩⟩
  · exact ⟨base.atByte _ _ (by simp),base.atByte _ _ (by simp),
      base.atByte _ _ (by simp),base.atByte _ _ (by simp)⟩
  · intro n lt
    exact h.tie (List.all_eq_true.mp rels n (List.mem_range.mpr lt))

theorem Fits.entry_of_text {s : Node} {c : Plan.Core} {text : String}
    (h : Fits s c.p) (code : Code cart c.p) (flags : Aligned c)
    (check : areaTest text s = true) : Entry (Area.ofText text).Between c :=
  h.entry code flags check

#print axioms Fits.entry_of_text
end Smb.Bound.Sweep
