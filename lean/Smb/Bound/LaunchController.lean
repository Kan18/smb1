import Smb.Bound.LaunchMovePart

namespace Smb.Bound.LaunchMotion
open Smb.Model.Play Smb.Model.Game.BonusCoinLink Smb.Movement Smb.Sim

/-- Old launch input layout, decoded from the effective joypad with the
running-timer flag taken after the frame's timer routine. -/
def padInput (pad : UInt8) (timer : Bool) : In :=
  ⟨pad &&& 1 != 0, pad &&& 2 != 0, pad &&& 0x40 != 0, pad &&& 0x80 != 0,
    pad &&& 0x38 != 0, pad &&& 4 != 0, timer⟩

def rawLR (i : In) : UInt8 := (if i.r then 1 else 0) ||| (if i.l then 2 else 0)
def heldA (i : In) : UInt8 := if i.a then 0x80 else 0
def effectiveLR (i : In) (s : S) : UInt8 := if i.down && s.st == 0 then 0 else rawLR i
def skidMask (i : In) : UInt8 :=
  rawLR i ||| (if i.b then 0x40 else 0) ||| (if i.other || i.down then 0x20 else 0)

private theorem pad_fields (pad : UInt8) (timer : Bool) (s : S) :
    let i := padInput pad timer
    rawLR i = pad &&& 3 ∧ heldA i = pad &&& 0x80 ∧
    effectiveLR i s = (bif pad &&& 4 != 0 && s.st == 0 && pad &&& 3 != 0 then 0 else pad &&& 3) ∧
    (skidMask i = 0 ↔ pad &&& 0x7F = 0) ∧ skidMask i &&& 3 = pad &&& 3 := by
  simp only [padInput,effectiveLR,rawLR,heldA,skidMask,bne]
  bv_decide

private theorem skid_inputs (pad : UInt8) (timer : Bool) (lr : UInt8) (s : S) :
    skid (pad &&& 0x7F) lr s = skid (skidMask (padInput pad timer)) lr s := by
  obtain ⟨_,_,_,idle,direction⟩ := pad_fields pad timer s
  have same : pad &&& 0x7F &&& 3 = pad &&& 3 := by bv_decide
  unfold skid
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,ne_eq,idle,direction,same]

theorem ctrl_frame (r : Ram) (a : UInt16)
    (h6 : (a == 0x6FC) = false) (hA : (a == 0x0A) = false) (hC : (a == 0x0C) = false)
    (hB : (a == 0x0B) = false) : ctrlInApply r a = r a := by
  simp only [ctrlInApply,h6,hA,hC,hB,Bool.cond_false,Bool.cond_self]

theorem ctrl_terrain (r : Ram) : tR (ctrlInApply r) = tR r := by
  simp (disch := decide) only [tR,ctrl_frame]

theorem ctrl_inputs (r : Ram) (eng : r 0x0E = 8) (land : r 0x74E ≠ 0) :
    let b := r 0x6FC
    let i := padInput b (r 0x783 != 0)
    let c := ctrlInApply r
    c 0x6FC = b ∧ c 0x0A &&& 0x80 = heldA i ∧
    (c 0x0A &&& 0x40 != 0) = i.b ∧ c 0x0C = effectiveLR i (tR r).s := by
  obtain ⟨_,a,lr,_,_⟩ := pad_fields (r 0x6FC) (r 0x783 != 0) (tR r).s
  have e : (r 0x0E == 0x0B) = false := by rw [eng]; decide
  have l : (r 0x74E == 0) = false := beq_eq_false_iff_ne.mpr land
  simp only [ctrlInApply,e,ctrlInJoy,ctrlInClear,l,Bool.false_and,Bool.cond_false,ctrlInDown,
    ctrlInJoy,ctrlInClear,l,Bool.false_and,Bool.cond_false]
  rw [a,lr]
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨rfl,?_,?_,rfl⟩
  · change (r 0x6FC &&& 0xC0) &&& 0x80 = r 0x6FC &&& 0x80
    bv_decide
  · change ((r 0x6FC &&& 0xC0) &&& 0x40 != 0) = (r 0x6FC &&& 0x40 != 0)
    simp only [bne]; bv_decide

theorem crouch_terrain (r : Ram) : tR (crouchApply r) = tR r := rfl

theorem crouch_read (r : Ram) {a : UInt16} (h : (a == 0x714) = false) : crouchApply r a = r a := by
  simp only [crouchApply,h,Bool.cond_false]

/-- The old mask distinguishes only an active button and the two direction
bits during the skid test. -/
theorem routine_project (r : Ram) (pad : UInt8) (i : In) (lr : UInt8)
    (input : i = padInput pad i.timer) (saved : r 0x6FC = pad) (direction : r 0x0C = lr)
    (a : r 0x0A &&& 0x80 = heldA i) :
    routineState r = routine (rawLR i) lr (heldA i) i (tR r).s := by
  have sm : skid (pad &&& 0x7F) lr (tR r).s = skid (skidMask i) lr (tR r).s := by
    exact (skid_inputs pad i.timer lr (tR r).s).trans (congrArg (fun v => skid (skidMask v) lr (tR r).s) input.symm)
  by_cases g : r 0x1D = 0
  · simpa only [routineState,g,ite_true,routine,tR,beq_self_eq_true,direction,saved,skidMask] using sm
  by_cases j : r 0x1D = 1
  · have rule :
        ((decide ((tR r).s.vy < 0x80) || !(heldA i != 0 && (tR r).s.prevA != 0)) &&
         (decide ((tR r).s.vy < 0x80) || decide ((tR r).s.y0 - (tR r).s.y ≥ (tR r).s.rise))) = airFall r := by
      rw [← a]
      simp only [tR,airFall,bne]; bv_decide
    have rg : ((tR r).s.st == 0) = false := beq_eq_false_iff_ne.mpr g
    have rj : ((tR r).s.st == 1) = true := beq_iff_eq.mpr j
    simp only [routineState,routine,if_neg g,rg,rj,Bool.false_eq_true,ite_false,ite_true,
      j,eq_self,true_and,rule]
    cases airFall r <;> rfl
  · simp only [routineState,routine,tR,g,j,false_and,ite_false,beq_iff_eq]

#print axioms ctrl_inputs
end Smb.Bound.LaunchMotion
