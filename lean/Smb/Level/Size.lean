import Smb.Level.Move
import Smb.Level.Fall
import Smb.Level.Ins

/-!
# Mario's routine while he is changing size

With `$70B` set the movement at `$B33E` returns at once: he does not move. The rest of his routine runs as always: the
pads, friction, the scroll by the amount `$6FF` left from an earlier frame, his place on the screen, the bounding box.
`Thru.size` gives the game's cells at the collision with the background, `$B15A`, as `sizeRam r`.
-/
namespace Smb.Level
open Smb.Model.Play Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sim.Leaf Smb.Committed

/-- `PlayerCtrlRoutine` up to the background collision, without the movement. -/
def sizeRam (r : Ram) : Ram := relApply (scrollApply (ctrl2Apply (msPreApply (ctrlInApply r))))

def sizeCode : List (UInt16 × UInt8) :=
  [(0xB33E, 0xAD), (0xB33F, 0x0B), (0xB340, 7), (0xB341, 0xD0), (0xB342, 0x16), (0xB359, 0x60)]

theorem size_rom : sizeCode.all (fun q => romB q.1 == q.2) = true := by native_decide

section
variable {S : Spec} {r : Ram} {c : Plan.Core} {ks : List Rows}

open Ins Scroll in
/-- `lda $70B; bne $B359; rts`. -/
theorem size_step {I : Ram → Prop} {q : Ram} (size : q 0x70B ≠ 0) (watch : Watch S) (out : S.out q = false)
    (h : Stage I q 0xB33E 0xF5 c) : Thru S playerAvoid c (Stage I q 0xB12E 0xF7) := by
  have quiet := quiet_of_stage watch out h
  have B {a : UInt16} {v : UInt8} (hm : (a, v) ∈ sizeCode) (ha : 0x8000 ≤ a) : c.p.prg (a &&& 0x7FFF) = v :=
    (h.here.code a ha).trans (by simpa using List.all_eq_true.1 size_rom _ hm)
  have R (a : UInt16) (h : 0x8000 ≤ a ∧ a ≤ 0xFFF0 ∧ a ≠ 0x90CC) : Rom a := ⟨h.1, h.2.1, h.2.2⟩
  have away {g : Regs} (a : UInt16) (e : g.pc = a) (n : a ≠ 0x8178 ∧ a ≠ Plan.idlePC ∧ a ∉ playerAvoid) :
      g.pc ≠ 0x8178 ∧ g.pc ≠ Plan.idlePC ∧ g.pc ∉ playerAvoid := by rw [e]; exact n
  have s70B : c.p.ram 0x70B ≠ 0 := by rw [h.agree 0x70B (by decide)]; exact size
  have lo : c.p.ram 0x1F6 = 0x2D := h.frm (0x1F6, 0x2D) (by decide)
  have hi : c.p.ram 0x1F7 = 0xB1 := h.frm (0x1F7, 0xB1) (by decide)
  have is0 : Is c.p.prg ⟨0xB33E, c.p.regs.a, c.p.regs.x, c.p.regs.y, 0xF5, c.p.regs.p⟩ c.p.ram c := by
    refine ⟨?_, rfl, rfl, h.here.bad, h.here.nmiOff⟩
    have e1 : c.p.regs.pc = 0xB33E := h.here.pc
    have e2 : c.p.regs.s = 0xF5 := h.here.sp
    generalize c.p.regs = g at e1 e2
    obtain ⟨_, _, _, _, _, _⟩ := g
    simp only at e1 e2; subst e1 e2; rfl
  have f0 : c.p.regs.p &&& 4 ≠ 0 := h.here.i
  have f1 : nz c.p.regs.p (c.p.ram 0x70B) &&& 4 ≠ 0 := by
    have e := nz_3C c.p.regs.p (c.p.ram 0x70B)
    generalize nz c.p.regs.p (c.p.ram 0x70B) = p at e ⊢
    generalize c.p.regs.p = p' at e f0
    bv_decide
  refine one (lda_abs (b := 0x0B) (c := 7) (n := 0xB341) (R _ (by decide)) f0 (B (by decide) (by decide)) (B (by decide) (by decide))
    (B (by decide) (by decide)) (by decide) (by decide)) quiet (away 0xB33E rfl (by decide)) ?_ c is0
  rw [show base 0x0B 7 = 0x70B by decide]
  refine one (bne (b := 0x16) (n := 0xB343) (t := 0xB359) (R _ (by decide)) f1 (B (by decide) (by decide)) (B (by decide) (by decide))
    (by decide) (by decide) (by decide)) quiet (away 0xB341 rfl (by decide)) ?_
  rw [ite_eq_left ((nz_2 _ _).2 s70B)]
  refine one (rts (l := 0x2D) (h := 0xB1) (n := 0xB12E) (R _ (by decide)) f1 (B (by decide) (by decide)) (by rw [← lo]; rfl) (by rw [← hi]; rfl)
    (by decide) (by decide)) quiet (away 0xB359 rfl (by decide)) ?_
  intro c' J
  refine Thru.done J.bad (by rw [J.ram]; exact quiet) ⟨?_, by rw [J.ram]; exact h.agree, by rw [J.ram]; exact h.inv, ?_⟩
  · exact ⟨by rw [J.regs], fun a ha => by rw [J.prg]; exact h.here.code a ha, J.bad, by rw [J.regs]; exact f1, J.nmi, by rw [J.regs]; rfl⟩
  · intro e he
    rw [J.ram]
    exact h.frm e (by revert e; decide)

/-- **His routine while he is changing size**, up to the collision with the background. -/
theorem Thru.size (n3 : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) (size : r 0x70B ≠ 0) (watch : Watch S) (still : stillRows ks = true)
    (out : S.out r = false) (h : Stage (Inv ks) r 0xB0E9 0xF7 c) :
    Thru S playerAvoid c (Stage (Inv ks) (sizeRam r) 0xB15A 0xF7) := by
  obtain ⟨t1, t2, -, -, -, -, -⟩ := calm_tables
  obtain ⟨-, -, u3, u4, u5, u6, u7⟩ := calm_tables2
  have none : ∀ q : Ram, Rows.Holds [] q := fun _ _ hd => absurd hd (by simp)
  have o1 := calm_ctrlIn.out watch out
  have o2 := calm_ms.out watch o1
  have e1 : ctrlInApply r 0x1D = r 0x1D := by
    simp only [ctrlInApply, show ((0x1D : UInt16) == 0x6FC) = false from rfl, show ((0x1D : UInt16) == 0x0A) = false from rfl,
      show ((0x1D : UInt16) == 0x0B) = false from rfl, show ((0x1D : UInt16) == 0x0C) = false from rfl, Bool.cond_false, Bool.cond_self]
  have sz : msPreApply (ctrlInApply r) 0x70B ≠ 0 := by
    have e : msPreApply (ctrlInApply r) 0x70B = r 0x70B := Fall.pre_same r 0x70B (by decide)
    rw [e]; exact size
  refine (Thru.free [] (none _) t1 (done_ctrlIn (still_ctrlIn.keeps still) r) watch out h).bind fun _ h => ?_
  refine (Thru.free [(0x1D, .set [0, 1, 2])] (by
    intro d hd
    obtain rfl := List.mem_singleton.1 hd
    show (VS.set [0, 1, 2]).mem (ctrlInApply r 0x1D) = true
    rw [e1]; rcases n3 with e | e | e <;> rw [e] <;> rfl) t2
    (done_msPre (still_ms.keeps still) _ (by rw [e1]; rcases n3 with e | e | e <;> rw [e] <;> decide)) watch o1 h).bind fun _ h => ?_
  refine (size_step sz watch o2 h).bind fun _ h => ?_
  refine (Thru.free [] (none _) u3 (done_ctrl2 (still_ctrl2.keeps still) _) watch o2 h).bind fun _ h => ?_
  have o4 := calm_ctrl2.out watch o2
  refine (Thru.free [] (none _) u4 (done_scroll (still_scroll.keeps still) _) watch o4 h).bind fun _ h => ?_
  have o5 := calm_scroll.out watch o4
  simp only [Bool.and_eq_true] at u6 u7
  refine (Thru.leafWith check_offs1 u6.1 (leafStill_pre u6.2) (leafStill_keeps u6.2 still) watch o5 h).bind fun _ h => ?_
  refine (Thru.free [] (none _) u5 (done_rel (still_rel.keeps still) _) watch o5 h).bind fun _ h => ?_
  exact Thru.leafWith check_bbox u7.1 (leafStill_pre u7.2) (leafStill_keeps u7.2 still) watch (calm_rel.out watch o5) h

#print axioms Thru.size
end
end Smb.Level
