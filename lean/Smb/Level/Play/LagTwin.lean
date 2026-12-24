import Smb.Level.Play.LagLaws

/-!
# Two runs from one state

The speed behind a run of the physics is known from its last four bits (they are in `$400`) and from `$700`, whatever the buttons were (`twin_speed`). So two accounts of a frame that agree in these two cells are about the
same movement.
-/
namespace Smb.Level.Play.Lag
open Smb.Bound.Opening33 Smb.Bound.SpeedLink Smb.Model.Play
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem twin_speed (x : X) (st lr area ab timer sb coll st' lr' area' ab' timer' sb' coll' : UInt8) (g : gait x = true) (ok : speedOk x.v = true) (p : pressed st lr sb) (p' : pressed st' lr' sb')
    (low : (stepX x st lr area ab timer 8 sb coll).v <<< 4 = (stepX x st' lr' area' ab' timer' 8 sb' coll').v <<< 4)
    (size : (stepX x st lr area ab timer 8 sb coll).xa = (stepX x st' lr' area' ab' timer' 8 sb' coll').xa) :
    (stepX x st lr area ab timer 8 sb coll).v = (stepX x st' lr' area' ab' timer' 8 sb' coll').v := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [gait, pressed, stepX, xPhysics, animSpeed, imposeFriction, tbl3, speedOk, bne] at *
  bv_decide
#print axioms twin_speed
end Smb.Level.Play.Lag
