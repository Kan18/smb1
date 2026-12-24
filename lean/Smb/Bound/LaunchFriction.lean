import Smb.Bound.LaunchMotion

/-! The current game's collision-masked friction row against the old room
and launch movement models. The unmasked direction selects whether the row
is called in midair. The collision bits select its direction once called. -/
namespace Smb.Bound.LaunchMotion
open Smb.Model.Play Smb.Model.Game.BonusCoinLink Smb.Movement

private theorem friction_state (s : S) (lr mask maxr maxl lo hi : UInt8)
    (run : (s.st == 0 || lr != 0) = true) (cap : maxr < 0x80) :
    let o := imposeFriction lr mask s.v s.f lo hi maxr maxl
    {s with v := o.speed, f := o.mf2, abs := o.xAbs} =
      tFriction lr (lr &&& mask) maxr maxl (hi.toUInt16 <<< 8 ||| lo.toUInt16) s := by
  have low : (hi.toUInt16 <<< 8 ||| lo.toUInt16).toUInt8 = lo := by bv_decide
  have high : ((hi.toUInt16 <<< 8 ||| lo.toUInt16) >>> 8).toUInt8 = hi := by bv_decide
  simp only [tFriction,run,ite_true,low,high]
  unfold imposeFriction
  generalize (lr &&& mask) = masked
  let d : UInt8 := if masked ≠ 0 then (if masked &&& 1 ≠ 0 then 1 else 2)
    else if s.v = 0 then 0 else if s.v < 0x80 then 2 else 1
  let right := masked != 0 && masked &&& 1 != 0 || masked == 0 && s.v != 0 && 0x80 ≤ s.v
  let moving := masked != 0 || s.v != 0
  have dirs : (d = 1 ↔ right = true) ∧ (d = 0 ↔ moving = false) := by
    dsimp [d,right,moving]; simp only [bne]; bv_decide
  dsimp only
  by_cases one : d = 1
  · rw [if_neg (show d ≠ 0 by rw [one]; decide),if_pos one,if_pos (dirs.1.mp one)]
    unfold rightV absOf
    have carry : ((s.f.toUInt16 + lo.toUInt16) >>> 8).toUInt8 =
        (if s.f.toUInt16 + lo.toUInt16 > 255 then 1 else 0) := by bv_decide
    have frac : (s.f.toUInt16 + lo.toUInt16).toUInt8 = s.f + lo := by bv_decide
    rw [← carry]
    split <;> rename_i c
    · simp only [c,ite_true,frac]
      have sign : maxr &&& 0x80 = 0 := by bv_decide
      simp [sign]
    · simp only [c,ite_false,frac,S.mk.injEq,and_true,true_and,bne]; bv_decide
  · rw [if_neg (show right ≠ true from fun h => one (dirs.1.mpr h))]
    by_cases zero : d = 0
    · rw [if_pos zero,if_neg (show moving ≠ true by rw [dirs.2.mp zero]; decide)]
    · have goes : moving = true := by cases m : moving <;> simp_all
      rw [if_neg zero,if_neg one,if_pos goes]
      unfold leftV absOf
      simp only [S.mk.injEq,and_true,true_and,bne]
      bv_decide


theorem friction_project (r : Ram) (lr : UInt8)
    (run : (r 0x1D == 0 || lr != 0) = true) (cap : r 0x456 < 0x80) :
    let t := tR r
    let add := (r 0x701).toUInt16 <<< 8 ||| (r 0x702).toUInt16
    tR (fricApply lr r) = {t with s := tFriction lr (lr &&& t.coll) (r 0x456) (r 0x450) add t.s} := by
  dsimp only
  rw [← friction_state _ _ _ _ _ _ _ run cap]
  simp (config := {decide := true}) only [fricApply,fricOf,tR,Ram.set,ite_false,ite_true]

end Smb.Bound.LaunchMotion
