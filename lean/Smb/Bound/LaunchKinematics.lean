import Smb.Bound.LaunchFriction
import Smb.Model.Play.Air

/-! Transport of the fixed-point motion rows into the faithful terrain state.
The velocity range is the one used in the cartridge's gravity theorem. -/
namespace Smb.Bound.LaunchMotion
open Smb.Model.Play Smb.Model.Game.BonusCoinLink Smb.Movement Smb.Routine

private def packed (page x sub : UInt8) := page.toUInt32 <<< 16 ||| x.toUInt32 <<< 8 ||| sub.toUInt32

def advance (pos : UInt32) (v : UInt8) : UInt32 :=
  (pos + (if v < 0x80 then v.toUInt32 else v.toUInt32 ||| 0xFFFFFF00) * 16) &&& 0xFFFFFF

private theorem advance_eq (v page x sub : UInt8) :
    let o := movePlayerHorizontally 0 v sub x page
    packed o.page o.x o.mf = advance (packed page x sub) v := by
  simp only [advance,packed,movePlayerHorizontally,ne_self_iff_false,ite_false]
  bv_decide (config := {enums := false})

theorem horizontal_project (r : Ram) (js : r 0x70E = 0) :
    tR ((mphApply r).set 0x6FF (mphOf r).a) = {tR r with pos := advance (tR r).pos (r 0x57)} := by
  simp (config := {decide := true}) only [tR, mphApply, Ram.set, ite_false, ite_true,
    T.mk.injEq, and_true, true_and, mphOf, js]
  exact advance_eq _ _ _ _

private theorem fall_velocity (vy f g : UInt8) (range : vy + 0x40 < 0x80) :
    let v := gravityVel 0 g 0 4 (vy.toUInt16 <<< 8 ||| f.toUInt16)
    let nv := (vy.toUInt32 <<< 8 ||| f.toUInt32) + g.toUInt32
    let clamp := (nv >>> 8).toUInt8 - 4 &&& 0x80 == 0 && nv.toUInt8 ≥ 0x80
    (v >>> 8).toUInt8 = (if clamp then (4 : UInt8) else (nv >>> 8).toUInt8) ∧
    v.toUInt8 = (if clamp then (0 : UInt8) else nv.toUInt8) := by
  simp only [gravityVel,Bool.cond_true]
  bv_decide (config := {enums := false})

private theorem fall_position (page y sub vy f : UInt8) :
    let pos := packed page y sub
    let np := pos + ((if vy < 0x80 then vy.toUInt32 else vy.toUInt32 ||| 0xFFFFFF00) <<< 8 ||| f.toUInt32)
    let p := (pos + sext16 (vy.toUInt16 <<< 8 ||| f.toUInt16)) &&& 0xFFFFFF
    p.toUInt8 = np.toUInt8 ∧ (p >>> 8).toUInt8 = (np >>> 8).toUInt8 ∧
      (p >>> 16).toUInt8 = (np >>> 16).toUInt8 := by
  unfold sext16
  bv_decide (config := {enums := false})

theorem gravity_project (r : Ram) (air : r 0x1D ≠ 0) (range : r 0x9F + 0x40 < 0x80) :
    tR (gravApply r) = tFall (tR r) := by
  obtain ⟨sv,sf⟩ := fall_velocity _ (r 0x433) (r 0x709) range
  obtain ⟨sub,y,pg⟩ := fall_position (r 0xB5) (r 0xCE) (r 0x416) (r 0x9F) (r 0x433)
  unfold packed at sub y pg
  simp (config := {decide := true}) only [tFall,tR,gravApply,ypos24,yvel16,Ram.set,
    show dummyIdx 0 = 0x416 by decide,show yForceIdx 0 = 0x433 by decide,show ySpeedIdx 0 = 0x9F by decide,
    show yPosIdx 0 = 0xCE by decide,show yHighIdx 0 = 0xB5 by decide,
    bne_iff_ne, air,ite_true,ite_false,sub,y,pg,sv,sf]
  rw [if_pos air]
  simp only [T.mk.injEq, S.mk.injEq, true_and, and_true]
  all_goals bv_decide (config := {enums := false})

#print axioms horizontal_project
#print axioms gravity_project
end Smb.Bound.LaunchMotion
