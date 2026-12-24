import Smb.Level.Surface.PoleWalks

/-!
# What the collision does to him, at any place

`any_collides`: wherever he is, on the paths that the closed form `bgcApply` covers (`bgcOk`, `Model/Play/Bgc.lean`), the collision behind his routine is one of `Falls`
to his height, leaves his speed or sets it to 0, and moves him by a pixel at most. Nothing is asked of the map but `bgcOk`. With `Fair.ways`, `Fair.bump` and `Fair.lands`
this keeps `Fair` from the exit pipe to the pole.
-/
namespace Smb.Level.Surface
open Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Level.Play
open Smb.Bound.Opening33 (X stopped readX)
set_option maxRecDepth 12000

theorem headSpeed_or (q : Ram) (yb : UInt8) : headSpeed cart q yb = q 0x9F ∨ (headSpeed cart q yb = 1 ∧ 0x80 ≤ q 0x9F) := by
  unfold headSpeed
  cases hb : headBumps cart q yb
  · exact .inl rfl
  · refine .inr ⟨rfl, ?_⟩
    unfold headBumps headBlocked at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.1.1.2

theorem impede_keep (w : UInt8) (f : Ram) (i : UInt16) (h : i ∉ ([0x490, 0x57, 0x785, 0x86, 0x6D, 0] : List UInt16)) : impedeRam w f i = f i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold impedeRam
  simp only [beq_false_of_ne h.1, beq_false_of_ne h.2.1, beq_false_of_ne h.2.2.1, beq_false_of_ne h.2.2.2.1, beq_false_of_ne h.2.2.2.2.1,
    beq_false_of_ne h.2.2.2.2.2, Bool.cond_false]
  cases impedeInto w f <;> rfl

theorem impede_speed (w : UInt8) (f : Ram) : impedeRam w f 0x57 = f 0x57 ∨ impedeRam w f 0x57 = 0 := by
  unfold impedeRam
  simp only [show ((0x57 : UInt16) == 0x490) = false from by decide, BEq.rfl, Bool.cond_false, Bool.cond_true]
  cases impedeInto w f
  · exact .inl rfl
  · exact .inr rfl

/-- The collision changes nothing up and down but what the check of head and feet does. -/
theorem bgc_foot {r : Ram} (go : bgcGo r = true) {i : UInt16} (w : bgcW.contains i = true) (h : i ∉ ([0x490, 0x57, 0x785, 0x86, 0x6D, 0] : List UInt16)) :
    bgcApply r i = footApply (bgcPre r) (bgcY (bgcPre r)) i := by
  unfold bgcApply bgcRaw
  simp only [w, go, Bool.not_true, Bool.cond_false, Bool.cond_true]
  cases impeded cart (bgcPre r) (bgcY (bgcPre r)) <;> cases sideBlocks cart (bgcSideRam (bgcPre r) (bgcY (bgcPre r))) <;>
    simp only [Bool.cond_false, Bool.cond_true]
  exact impede_keep _ _ _ h

theorem any_falls {r : Ram} (enter : bgcEnter r = true) (spring : r 0x70E = 0) (c : Foot) : Falls c (airOf r) (footOf (bgcApply r)) := by
  have kp (i : UInt16) (h : bgcW.contains i = false) : bgcApply r i = r i := bgcApply_keep r h
  have o {i : UInt16} (h1 : i ≠ 0x1D) (h2 : i ≠ 0x490) : bgcPre r i = r i := bgcPre_other r h1 h2
  have air : (footOf (bgcApply r)).air = ⟨cat (bgcApply r 0xCE) (r 0x416), cat (bgcApply r 0x9F) (bgcApply r 0x433), r 0x709, r 0x70A⟩ := by
    show airOf (bgcApply r) = _
    unfold airOf
    rw [kp 0x416 (by decide), kp 0x709 (by decide), kp 0x70A (by decide)]
  have st : (footOf (bgcApply r)).st = bgcApply r 0x1D := rfl
  cases go : bgcGo r
  · -- off the screen
    have raw (i : UInt16) (h : bgcW.contains i = true) : bgcApply r i = bgcPre r i := by
      unfold bgcApply bgcRaw; simp only [h, go, Bool.not_false, Bool.cond_true]
    refine .air ?_ fun z => absurd z (by rw [st, raw _ (by decide)]; exact st_pre enter)
    rw [air, raw 0xCE (by decide), raw 0x9F (by decide), raw 0x433 (by decide), o (by decide) (by decide), o (by decide) (by decide), o (by decide) (by decide)]; rfl
  let q := bgcPre r
  let y := bgcY (bgcPre r)
  have e1 := bgc_foot go (i := 0x1D) (by decide) (by decide)
  have eC := bgc_foot go (i := 0xCE) (by decide) (by decide)
  have e9 := bgc_foot go (i := 0x9F) (by decide) (by decide)
  have e4 := bgc_foot go (i := 0x433) (by decide) (by decide)
  have hold : springHold cart q y = false := by unfold springHold; rw [show q 0x70E = 0 from (o (by decide) (by decide)).trans spring]; exact Bool.and_false _
  cases L : lands cart q y
  · have s0 : bgcApply r 0x1D ≠ 0 := by
      have : footApply q y 0x1D = q 0x1D := by unfold footApply; simp [L, hold]
      rw [e1, this]; exact st_pre enter
    have fC : bgcApply r 0xCE = r 0xCE := by
      have : footApply q y 0xCE = q 0xCE := by unfold footApply; simp [L]
      rw [eC, this]; exact o (by decide) (by decide)
    have f4 : bgcApply r 0x433 = r 0x433 := by
      have : footApply q y 0x433 = q 0x433 := by unfold footApply; simp [L]
      rw [e4, this]; exact o (by decide) (by decide)
    have f9 : bgcApply r 0x9F = headSpeed cart q y := by
      have : footApply q y 0x9F = headSpeed cart q y := by unfold footApply; simp [L]
      rw [e9, this]
    rw [fC, f4, f9] at air
    have q9 : q 0x9F = r 0x9F := o (by decide) (by decide)
    rcases headSpeed_or q y with h | ⟨h, up⟩
    · exact .air (by rw [air, h, q9]; rfl) fun z => absurd z s0
    · rw [q9] at up
      refine .bump (by show 0x8000 ≤ cat _ _; rw [(cat_ge _ _).2.2.2.2]; exact up) s0 ?_
      rw [air, h, cat_one (r 0x9F)]; rfl
  · refine .land ?_ ?_
    · have : footApply q y 0x1D = 0 := by unfold footApply; simp [L]
      rw [st, e1, this]
    · have fC : footApply q y 0xCE = q 0xCE &&& 0xF0 := by unfold footApply; simp [L]
      have f4 : footApply q y 0x433 = 0 := by unfold footApply; simp [L]
      have f9 : footApply q y 0x9F = 0 := by unfold footApply; simp [L]
      rw [air, eC, e4, e9, fC, f4, f9, show q 0xCE = r 0xCE from o (by decide) (by decide), cat_row]; rfl

theorem foot_57 (q : Ram) (y : UInt8) : footApply q y 0x57 = q 0x57 ∨ footApply q y 0x57 = 0 := by
  have e : footApply q y 0x57 = bif impeded cart q y then impedeRam (q 0x45) q 0x57 else q 0x57 := by unfold footApply; simp
  rw [e]
  cases impeded cart q y
  · exact .inl rfl
  · exact impede_speed _ _

theorem pick_57 (e i b : Bool) (w : UInt8) (q g : Ram) (f : g 0x57 = q 0x57 ∨ g 0x57 = 0) :
    (bif e then q else bif i then g else bif b then impedeRam w g else g) 0x57 = q 0x57 ∨
      (bif e then q else bif i then g else bif b then impedeRam w g else g) 0x57 = 0 := by
  cases e
  · cases i
    · cases b
      · exact f
      · exact (impede_speed w g).elim (fun h => f.imp h.trans h.trans) .inr
    · exact f
  · exact .inl rfl

theorem raw_57 (r : Ram) : bgcRaw r 0x57 = bgcPre r 0x57 ∨ bgcRaw r 0x57 = 0 := by
  have f := foot_57 (bgcPre r) (bgcY (bgcPre r))
  have k := pick_57 (!bgcGo r) (impeded cart (bgcPre r) (bgcY (bgcPre r))) (sideBlocks cart (bgcSideRam (bgcPre r) (bgcY (bgcPre r))))
    (sideOf cart (bgcSideRam (bgcPre r) (bgcY (bgcPre r)))) (bgcPre r) (footApply (bgcPre r) (bgcY (bgcPre r))) f
  unfold bgcRaw
  exact k

/-- His speeds: as his routine left them, or stopped. -/
theorem any_speeds {r : Ram} {y : X} (hx : readX r = stopped y y.v) : readX (bgcApply r) = stopped y (bgcApply r 0x57) ∧
    (bgcApply r 0x57 = y.v ∨ bgcApply r 0x57 = 0) := by
  have kp (i : UInt16) (h : bgcW.contains i = false) : bgcApply r i = r i := bgcApply_keep r h
  have ev : r 0x57 = y.v := congrArg X.v hx
  have raw : bgcApply r 0x57 = bgcRaw r 0x57 := by
    unfold bgcApply; rw [show bgcW.contains 0x57 = true from by decide]; rfl
  refine ⟨?_, ?_⟩
  · have : readX (bgcApply r) = { readX r with v := bgcApply r 0x57 } := by
      unfold readX
      rw [kp 0x705 (by decide), kp 0x33 (by decide), kp 0x45 (by decide), kp 0x700 (by decide), kp 0x703 (by decide)]
    rw [this, hx]; rfl
  · rw [raw, ← ev]
    exact (raw_57 r).imp (·.trans (bgcPre_other r (by decide) (by decide))) id

/-- **`Fair` through one run of his routine and the collision behind it.** -/
theorem Fair.through {c c' : Foot} (row : c.st = 0 → c.air.p &&& 0xF00 = 0) (f : Fair c.air) {y : X} {m : Int} {b : AirS} (mv : Round.Treads c y m b)
    (fa : Falls c b c') : Fair c'.air ∧ (c'.st = 0 → c'.air.p &&& 0xF00 = 0) := by
  have fb : Fair b := by
    cases mv with
    | ground _ _ _ => exact f
    | jump _ _ s _ _ _ => exact leap_fair (row s) _
    | flight _ _ _ _ _ _ _ w => exact f.ways w
  cases fa with
  | air e s => exact ⟨e ▸ fb, fun z => by rw [e, (s z).2]; exact row (s z).1⟩
  | bump up n e => exact ⟨e ▸ fb.bump up, fun z => absurd z n⟩
  | land _ e => exact ⟨e ▸ fb.lands, fun _ => by rw [e]; exact row_land _⟩

#print axioms any_falls
#print axioms any_speeds
#print axioms Fair.through
end Smb.Level.Surface
