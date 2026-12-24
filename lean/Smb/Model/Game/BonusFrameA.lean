import Smb.Bound.BonusBG

/-! Saved-input phase lemmas adapted from old BonusL2Step and BonusL2Collision. -/
namespace Smb.Model.Game.BonusFrame
set_option maxHeartbeats 3000000
open Smb.Movement Smb.Routine.BonusMapKeep Smb.Routine.BonusBG Smb.Routine.BonusBufSub

/-- Read the same terrain state with the previous-A bit from another phase of the tick. -/
def withA (t : T) (a : UInt8) : T := { t with s := { t.s with prevA := a } }

private theorem headA (m : Map) (t : T) (a : UInt8) :
    headCheck m (withA t a) = withA (headCheck m t) a := by
  unfold headCheck
  rw [show tileAt m (withA t a) 8 18 = tileAt m t 8 18 from rfl]
  dsimp only [withA]
  repeat' first | rfl | contradiction | (split <;> (try simp_all only [ite_true, ite_false, if_pos, if_neg]))

private theorem impedeA (t : T) (a d : UInt8) :
    impede (withA t a) d = withA (impede t d) a := by
  unfold impede
  dsimp only [withA]
  repeat' first | rfl | contradiction | (split <;> (try simp_all only [ite_true, ite_false, if_pos, if_neg]))

private theorem hitA (t : T) (a c d : UInt8) :
    sideHit (withA t a) c d = withA (sideHit t c d) a := by
  unfold sideHit
  simp only [show (withA t a).pos = t.pos from rfl, show (withA t a).s.st = t.s.st from rfl,
    show (withA t a).s.face = t.s.face from rfl]
  repeat' first | rfl | contradiction | exact impedeA {t with evt := 1} a d | apply impedeA | (split <;> (try simp_all only [ite_true, ite_false, if_pos, if_neg]))

private theorem actA (t k : T) (a c d : UInt8) :
    act (withA t a) c d (withA k a) = withA (act t c d k) a := by
  unfold act
  rw [show sideV (withA t a) c = sideV t c from rfl]
  cases sideV t c <;> first | rfl | apply hitA

private theorem feetA (t : T) (a l r : UInt8) (d : Bool) :
    feetV d (withA t a) l r = (feetV d t l r).map (fun u => withA u a) := by
  rw [feetV_C, feetV_C]
  unfold feetC
  dsimp only [withA]
  repeat' first | rfl | contradiction | (split <;> (try simp_all only [ite_true, ite_false, if_pos, if_neg]))

private theorem bodyA (m : Map) (t : T) (a : UInt8) (d : Bool) :
    body m d (withA t a) = withA (body m d t) a := by
  unfold body
  rw [feetA]
  simp only [show ∀ x y, tileAt m (withA t a) x y = tileAt m t x y from fun _ _ => rfl]
  cases feetV d t (tileAt m t 3 32) (tileAt m t 12 32) with
  | none => exact impedeA _ _ _
  | some u =>
    dsimp only [Option.map]
    by_cases e : u.evt == 4
    · simp [withA, e]
    · simp only [show (withA u a).evt = u.evt from rfl, e, if_false, sides]
      rw [actA, actA]
      rfl

private theorem coreA (m : Map) (t : T) (a : UInt8) (d : Bool) :
    coreF m d (withA t a) = withA (coreF m d t) a := by
  unfold coreF
  rw [headA]
  simp only [show ∀ u x y, tileAt m (withA u a) x y = tileAt m u x y from fun _ _ _ => rfl, show (withA t a).s.y = t.s.y from rfl]
  repeat' first | rfl | apply bodyA | (split <;> (try simp_all only [ite_true, ite_false, if_pos, if_neg]))

/-- SaveAB's phase adjustment commutes with every collision exit, including the side pipe. -/
theorem collideF_withA (m : Map) (t : T) (a : UInt8) (d : Bool) :
    collideF m d (withA t a) = withA (collideF m d t) a := by
  let t1 := if t.s.st == 0 || t.s.st == 3 then { t with s := {t.s with st := 2} } else t
  have h : (if t.s.st == 0 || t.s.st == 3 then { withA t a with s := { (withA t a).s with st := 2 } } else withA t a) = withA t1 a := by
    unfold t1
    split <;> rfl
  unfold collideF
  simp only [show (withA t a).s.st = t.s.st from rfl, h]
  change (if t1.yh != 1 then _ else if t1.s.y ≥ 0xCF then _ else _) = withA (if t1.yh != 1 then _ else if t1.s.y ≥ 0xCF then _ else _) a
  by_cases hy : (t1.yh != 1) = true <;> simp only [hy, ite_true, ite_false, Bool.false_eq_true] <;> try rfl
  by_cases hc : t1.s.y ≥ 0xCF <;> simp only [hc, ite_true, ite_false] <;> first | rfl | exact coreA m {t1 with coll := 255} a d

theorem withA_self (t : T) : withA t t.s.prevA = t := rfl

attribute [local irreducible] collideF

private theorem collide_prevA (m : Map) (d : Bool) (p : T) :
    (collideF m d p).s.prevA = p.s.prevA := by
  have h := collideF_withA m p p.s.prevA d
  rw [withA_self p] at h
  have he := congrArg (fun u : T => u.s.prevA) h
  exact he

theorem tStepF_prevA (m : Map) (x : In) (t : T) :
    (tStepF m x t).s.prevA = (if x.a then 0x80 else 0) := by
  rw [tStepF, collide_prevA]
  rfl

end Smb.Model.Game.BonusFrame
