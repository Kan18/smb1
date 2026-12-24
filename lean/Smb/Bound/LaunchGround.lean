import Smb.Bound.LaunchKinematics
import Smb.Bound.SpeedPlay

namespace Smb.Bound.LaunchMotion
open Smb.Model.Play Smb.Model.Game.BonusCoinLink Smb.Movement

/-- The two writes between the animation routine and the call to friction in
OnGroundStateSub. When no direction is held, the facing byte is preserved. -/
private def groundPrep (r : Ram) :=
  let a := animApply r
  if r 0x0C = 0 then a else a.set 0x33 (r 0x0C)

private theorem skid_project (r : Ram) :
    tR (groundPrep r) = { tR r with s := skid (r 0x6FC &&& 0x7F) (r 0x0C) (tR r).s } := by
  have mask : r 0x6FC &&& 0x7F &&& 3 = r 0x6FC &&& 3 := by bv_decide
  have cutoff : 0x0B ≤ r 0x700 ↔ ¬ r 0x700 < 0x0B := by bv_decide
  unfold groundPrep animApply animOf animSpeed skid
  by_cases lr : r 0x0C = 0 <;> by_cases fast : 0x1C ≤ r 0x700 <;>
    by_cases idle : r 0x6FC &&& 0x7F = 0 <;> by_cases dir : r 0x6FC &&& 3 = r 0x45 <;>
    by_cases slow : r 0x700 < 0x0B <;>
    simp (config := {decide := true}) only [tR, Ram.set, mask, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, fast, lr, idle, dir, cutoff, slow, not_true_eq_false,
      not_false_eq_true, true_and, false_and, and_true, and_false, ite_true, ite_false] <;> try rfl

/-- Speed and friction parameters live in different RAM cells from the skid
outputs. Combining these rows uses the actual collision mask. -/
def rowFriction (r : Ram) (s : S) :=
  tFriction (r 0x0C) (r 0x0C &&& r 0x490) (r 0x456) (r 0x450)
    ((r 0x701).toUInt16 <<< 8 ||| (r 0x702).toUInt16) s

private theorem prep_frame (r : Ram) {a : UInt16}
    (valid : a ∈ ([0x1D,0x70E,0x456,0x450,0x702,0x701] : List UInt16)) : groundPrep r a = r a := by
  have cutoff : 0x0B ≤ r 0x700 ↔ ¬ r 0x700 < 0x0B := by bv_decide
  unfold groundPrep animApply
  split <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at valid <;>
    rcases valid with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem ground_project (r : Ram) (ground : r 0x1D = 0) (spring : r 0x70E = 0)
    (cap : r 0x456 < 0x80) :
    let t := tR r
    let s := rowFriction r (skid (r 0x6FC &&& 0x7F) (r 0x0C) t.s)
    tR (onGroundApply r) = {t with s, pos := advance t.pos s.v} := by
  let a := groundPrep r
  let f := fricApply (r 0x0C) a
  have keep (b : UInt16) (hb : b ∈ ([0x1D,0x70E,0x456,0x450,0x702,0x701] : List UInt16)) :
      a b = r b := prep_frame _ hb
  have hf := friction_project a (r 0x0C) (by simp [keep 0x1D (by decide),ground])
    (by rwa [keep 0x456 (by decide)])
  have move := horizontal_project f (by
    rw [show f 0x70E = a 0x70E from SpeedPlay.fric_frame _ _ _ (by decide) (by decide) (by decide),
      keep 0x70E (by decide),spring])
  unfold onGroundApply
  change tR ((mphApply f).set 0x6FF (mphOf f).a) = _
  rw [move]
  change {tR f with pos := advance (tR f).pos (tR f).s.v} = _
  change tR f = _ at hf
  rw [hf,show tR a = _ from skid_project r,keep 0x456 (by decide),keep 0x450 (by decide),
    keep 0x701 (by decide),keep 0x702 (by decide)]
  rfl

#print axioms ground_project
end Smb.Bound.LaunchMotion
