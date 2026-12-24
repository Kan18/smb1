import Smb.Bound.Opening33Ram

/-!
# What one run of the physics does to his speed

`stepX` is the exact acceleration (`$B51C`, `$B58F`, `$B5CC`) on the six cells `X`: `$57`, `$705`, `$33`, `$45`, `$700`, `$703`. Here are the laws that `Lag.Go` asks for, for any buttons, left and right together too.
The ROM doubles the friction while he does not face where he goes (`$33` ≠ `$45`). `owe` counts that, and once more if he stands with `$45` = 3. `Gait` is what lasts of the six cells: if he moves, `$45` is his direction and
`$700` his speed.

The speed is counted from `$8000`, so that the prover can compare it without a sign: `base x` = `$8000` + 256·`$57` + `$705`.
-/
namespace Smb.Level.Play.Lag
open Smb.Bound.Opening33 Smb.Bound.SpeedLink Smb.Model.Play

def base (x : X) : UInt16 := x.v.toUInt16 * 256 + x.f.toUInt16 + 0x8000
/-- The same, but at least 0. -/
def fwd (x : X) : UInt16 := if base x < 0x8000 then 0x8000 else base x
def owe (x : X) : UInt16 := (if x.face ≠ x.md then 1 else 0) + (if x.v = 0 ∧ x.md = 3 then 1 else 0)
/-- `$703` ≠ 0 or `$700` ≥ 28. The last part is what a skid in that state can leave behind. -/
def hot (x : X) : Bool := x.rs != 0 || 28 ≤ x.xa || (x.v == 0 && x.md == 3 && x.face != 3 && 152 < x.f)
/-- Stopped, with `$700` still at 25 or more. -/
def rushed (x : X) : Bool := x.v == 0 && 25 ≤ x.xa

/-- What lasts. -/
def gait (x : X) : Bool :=
  (x.v == 0 || (x.md == (if x.v < 128 then 1 else 2) && x.xa == (if x.v < 128 then x.v else 0 - x.v))) && x.md ≤ 3 && 1 ≤ x.face && x.face ≤ 3 && (!(x.v == 0 && x.md == 3) || x.xa == 0)

/-- The cells behind the routine: the screen's edge may have taken his speed. -/
def after (x : X) (st lr area ab timer sb coll v : UInt8) : X := stopped (stepX x st lr area ab timer 8 sb coll) v

section
variable (x : X) (st lr area ab timer sb coll : UInt8)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- The buttons of a frame: on the ground, `$0C` is what `$6FC` says. -/
def pressed (st lr sb : UInt8) : Prop := lr ≤ 3 ∧ (st = 0 → lr = if sb &&& 4 ≠ 0 ∧ sb &&& 3 ≠ 0 then 0 else sb &&& 3)

theorem law_slow (g : gait x = true) (ok : speedOk x.v = true) (p : pressed st lr sb) (q : rushed x = false) (s : base x < 0x8000 + 6400) :
    let t := base (stepX x st lr area ab timer 8 sb coll)
    let n := owe (after x st lr area ab timer sb coll (stepX x st lr area ab timer 8 sb coll).v)
    base x < 0x8000 ∧ t ≤ 0x8000 + 455 ∧ n ≤ 1 ∨ t + 152 * n ≤ fwd x + 152 * owe x + (if hot x then 416 else 304) ∧ t + 40 * n ≤ fwd x + 40 * owe x + 416 := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [base, fwd, owe, hot, rushed, gait, after, stopped, pressed, stepX, xPhysics, animSpeed, imposeFriction, tbl3, speedOk, bne] at *
  bv_decide

theorem law_fast (g : gait x = true) (ok : speedOk x.v = true) (p : pressed st lr sb) :
    let t := base (stepX x st lr area ab timer 8 sb coll)
    let n := owe (after x st lr area ab timer sb coll (stepX x st lr area ab timer 8 sb coll).v)
    (rushed x = false → t + 152 * n ≤ fwd x + 152 * owe x + 456 ∧ t + 40 * n ≤ fwd x + 40 * owe x + 456) ∧ (rushed x = true → t + 152 * n ≤ 0x8000 + 863 ∧ t + 40 * n ≤ 0x8000 + 751) ∧
      n ≤ 2 ∧ (0x8000 + 256 ≤ t → n ≤ 1) := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [base, fwd, owe, rushed, gait, after, stopped, pressed, stepX, xPhysics, animSpeed, imposeFriction, tbl3, speedOk, bne] at *
  bv_decide

theorem law_range (ok : speedOk x.v = true) :
    let t := base (stepX x st lr area ab timer 8 sb coll)
    t ≤ 0x8000 + 10495 ∧ t ≤ fwd x + 456 ∧ (if base x < 0x8000 then base x else 0x8000) ≤ t + 456 := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [base, fwd, stepX, xPhysics, animSpeed, imposeFriction, tbl3, speedOk, bne] at *
  bv_decide

theorem law_hot (g : gait x = true) (ok : speedOk x.v = true) (p : pressed st lr sb) (v : UInt8) (hv : v = (stepX x st lr area ab timer 8 sb coll).v ∨ v = 0) :
    let t := base (stepX x st lr area ab timer 8 sb coll)
    let y := after x st lr area ab timer sb coll v
    (hot y = true → hot x = true ∨ 0x8000 + 7168 ≤ t ∨ t < 0x8000 - 6912) ∧ (hot y = false → t < 0x8000 + 7168) ∧ (rushed y = true → rushed x = true ∨ 0x8000 + 6400 ≤ t ∨ t < 0x8000 - 6144) := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [base, hot, rushed, gait, after, stopped, pressed, stepX, xPhysics, animSpeed, imposeFriction, tbl3, speedOk, bne] at *
  bv_decide

theorem law_gait (g : gait x = true) (ok : speedOk x.v = true) (p : pressed st lr sb) (v : UInt8) (hv : v = (stepX x st lr area ab timer 8 sb coll).v ∨ v = 0) :
    gait (after x st lr area ab timer sb coll v) = true := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [gait, after, stopped, pressed, stepX, xPhysics, animSpeed, imposeFriction, tbl3, speedOk, bne] at *
  bv_decide
end

/-! ## A stop: the speed `$57` is set to 0 and the rest stays -/

section
variable (x : X)
set_option maxHeartbeats 4000000
def still (x : X) : X := { x with v := 0 }
theorem law_still (g : gait x = true) :
    gait (still x) = true ∧ owe (still x) = owe x ∧ hot (still x) = hot x ∧ owe x ≤ 2 ∧ (x.v ≠ 0 → owe x ≤ 1) ∧ (hot x = false → x.v = 0 → x.f.toUInt16 + 152 * owe x ≤ 456) ∧
      (rushed (still x) = true → rushed x = true ∨ 0x8000 + 6400 ≤ base x ∨ base x < 0x8000 - 6144) := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [base, gait, still, owe, hot, rushed, bne] at *
  bv_decide
end

#print axioms law_slow
end Smb.Level.Play.Lag
