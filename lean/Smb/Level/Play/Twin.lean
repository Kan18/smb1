import Smb.Level.Play.Steps

/-!
# His routine does not ask what he is doing, as long as he is alive

`Twin u v r r'`: the two states differ in `$0E` at most, which is neither 7 nor `$B` in them. His routine reads `$0E` for these two values only, so it leaves twins of twins (`Twin.move`). `freed r` is `r` with
`$0E` = 8, and `Stepped.freed` is his routine in it: what is proved of him in normal control holds of a hurt Mario too (`$0E` = `$A`), if it is read off the other cells. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb Smb.Model.Play Smb.Level Smb.Level.Fall Stride
open Smb.Bound.Opening33 (raw source)
open Smb.Bound.SpeedPlay (mvConc)
open Smb.Routine (ypos24 yvel16 yHighIdx yPosIdx dummyIdx ySpeedIdx yForceIdx)
open Smb.Sim (Mcell AgreeM)

/-- They differ in `$0E` at most, `u` and `v`, and he is alive in both. -/
structure Twin (u v : UInt8) (r r' : Ram) : Prop where
  same : ∀ i, i ≠ 0x0E → r' i = r i
  does : r 0x0E = u
  does' : r' 0x0E = v
  alive : (u ≠ 0x0B ∧ u ≠ 7) ∧ v ≠ 0x0B ∧ v ≠ 7

namespace Twin
variable {u v : UInt8} {r r' : Ram}

theorem one (t : Twin u v r r') : r 0x0E ≠ 0x0B ∧ r 0x0E ≠ 7 := by rw [t.does]; exact t.alive.1
theorem two (t : Twin u v r r') : r' 0x0E ≠ 0x0B ∧ r' 0x0E ≠ 7 := by rw [t.does']; exact t.alive.2

theorem set (t : Twin u v r r') (a : UInt16) {x y : UInt8} (e : y = x) (n : a ≠ 0x0E := by decide) : Twin u v (Ram.set r a x) (Ram.set r' a y) := by
  subst e
  refine ⟨fun i hi => ?_, by rw [Ram.set_ne _ _ n.symm]; exact t.does, by rw [Ram.set_ne _ _ n.symm]; exact t.does', t.alive⟩
  by_cases h : i = a
  · rw [h, Ram.set_same, Ram.set_same]
  · rw [Ram.set_ne _ _ h, Ram.set_ne _ _ h]; exact t.same i hi

/-- A step that is a function of the other cells and leaves `$0E` alone. -/
theorem of {f : Ram → Ram} (t : Twin u v r r') (h : ∀ i, i ≠ 0x0E → f r' i = f r i) (e : f r 0x0E = r 0x0E) (e' : f r' 0x0E = r' 0x0E) : Twin u v (f r) (f r') :=
  ⟨h, e.trans t.does, e'.trans t.does', t.alive⟩

theorem ctrl (t : Twin u v r r') : Twin u v (ctrlInApply r) (ctrlInApply r') := by
  have a : (r 0x0E == 0x0B) = false := by simpa using t.one.1
  have b : (r' 0x0E == 0x0B) = false := by simpa using t.two.1
  have j : ctrlInJoy r' = ctrlInJoy r := by
    unfold ctrlInJoy ctrlInClear
    rw [t.same 0x74E (by decide), t.same 0xB5 (by decide), t.same 0xCE (by decide), t.same 0x6FC (by decide)]
  have d : ctrlInDown r' = ctrlInDown r := by unfold ctrlInDown; rw [j, t.same 0x1D (by decide)]
  refine t.of (fun i hi => ?_) ?_ ?_
  · unfold ctrlInApply; rw [a, b, j, d, t.same i hi]
  · unfold ctrlInApply; rw [a]; rfl
  · unfold ctrlInApply; rw [b]; rfl

theorem crouch (t : Twin u v r r') : Twin u v (crouchApply r) (crouchApply r') := by
  refine t.of (fun i hi => ?_) rfl rfl
  unfold crouchApply
  rw [t.same 0x754 (by decide), t.same 0x1D (by decide), t.same 0x714 (by decide), t.same 0x0B (by decide), t.same i hi]

theorem jump (t : Twin u v r r') : Twin u v (jumpApply r) (jumpApply r') := by
  have e : jumpInOf r' = jumpInOf r := by
    unfold jumpInOf
    rw [t.same 0x70E (by decide), t.same 0x0A (by decide), t.same 0x0D (by decide), t.same 0x1D (by decide), t.same 0x704 (by decide), t.same 0x782 (by decide),
      t.same 0x9F (by decide), t.same 0xB5 (by decide), t.same 0xCE (by decide), t.same 0x700 (by decide), t.same 0x47D (by decide), t.same 0x754 (by decide)]
  unfold jumpApply
  rw [e]
  split
  · exact ((((((((((t.set 0x782 rfl).set 0x416 rfl).set 0x433 rfl).set 0x707 (t.same _ (by decide))).set 0x708 (t.same _ (by decide))).set 0x1D rfl).set 0x706 rfl).set 0x709 rfl).set 0x70A rfl).set 0x9F rfl).set 0xFF rfl
  · exact t

theorem xphys (t : Twin u v r r') : Twin u v (xPhysApply r) (xPhysApply r') := by
  have e : xPhysics (xPhysInOf r') = xPhysics (xPhysInOf r) := by
    unfold xPhysics xPhysInOf
    simp only [t.same 0x1D (by decide), t.same 0x700 (by decide), t.same 0x74E (by decide), t.same 0x0C (by decide), t.same 0x45 (by decide), t.same 0x0A (by decide),
      t.same 0x783 (by decide), t.same 0x703 (by decide), t.same 0x33 (by decide), t.one.2, t.two.2]
  unfold xPhysApply
  simp only [e]
  exact ((((t.set 0x450 rfl).set 0x456 rfl).set 0x702 rfl).set 0x701 rfl).set 0x783 rfl

theorem source (t : Twin u v r r') : Twin u v (source r) (source r') := t.ctrl.crouch.jump

theorem fric (t : Twin u v r r') {l l' : UInt8} (e : l' = l) : Twin u v (fricApply l r) (fricApply l' r') := by
  subst e
  have e : fricOf l' r' = fricOf l' r := by
    unfold fricOf
    rw [t.same 0x490 (by decide), t.same 0x57 (by decide), t.same 0x705 (by decide), t.same 0x702 (by decide), t.same 0x701 (by decide), t.same 0x456 (by decide), t.same 0x450 (by decide)]
  unfold fricApply
  rw [e]
  exact ((t.set 0x705 rfl).set 0x57 rfl).set 0x700 rfl

theorem mph_of (t : Twin u v r r') : mphOf r' = mphOf r := by
  unfold mphOf
  rw [t.same 0x70E (by decide), t.same 0x57 (by decide), t.same 0x400 (by decide), t.same 0x86 (by decide), t.same 0x6D (by decide)]
theorem mph (t : Twin u v r r') : Twin u v (mphApply r) (mphApply r') := by
  unfold mphApply
  rw [t.mph_of]
  exact ((t.set 0x400 rfl).set 0x86 rfl).set 0x6D rfl

theorem anim (t : Twin u v r r') : Twin u v (animApply r) (animApply r') := by
  have e : animOf r' = animOf r := by
    unfold animOf
    rw [t.same 0x700 (by decide), t.same 0x6FC (by decide), t.same 0x45 (by decide), t.same 0x33 (by decide), t.same 0x57 (by decide), t.same 0x705 (by decide), t.same 0x703 (by decide)]
  unfold animApply
  rw [e]
  exact ((((t.set 0x70C rfl).set 0x703 rfl).set 0x57 rfl).set 0x705 rfl).set 0x45 rfl

theorem ground (t : Twin u v r r') : Twin u v (onGroundApply r) (onGroundApply r') := by
  unfold onGroundApply
  simp only
  have c := t.same 0x0C (by decide)
  have h : Twin u v (if r 0x0C = 0 then animApply r else (animApply r).set 0x33 (r 0x0C)) (if r' 0x0C = 0 then animApply r' else (animApply r').set 0x33 (r' 0x0C)) := by
    rw [c]; split
    · exact t.anim
    · exact t.anim.set 0x33 rfl
  have f := h.fric c
  exact f.mph.set 0x6FF (congrArg MphOut.a f.mph_of)

theorem grav (t : Twin u v r r') : Twin u v (gravApply r) (gravApply r') := by
  have p : ypos24 r' 0 = ypos24 r 0 := by
    unfold ypos24
    rw [show yHighIdx 0 = 0xB5 from rfl, show yPosIdx 0 = 0xCE from rfl, show dummyIdx 0 = 0x416 from rfl, t.same 0xB5 (by decide), t.same 0xCE (by decide), t.same 0x416 (by decide)]
  have v : yvel16 r' 0 = yvel16 r 0 := by
    unfold yvel16
    rw [show ySpeedIdx 0 = 0x9F from rfl, show yForceIdx 0 = 0x433 from rfl, t.same 0x9F (by decide), t.same 0x433 (by decide)]
  unfold gravApply
  rw [p, v, t.same 0x709 (by decide)]
  exact ((((t.set 0x416 rfl).set 0xCE rfl).set 0xB5 rfl).set 0x433 rfl).set 0x9F rfl

theorem air (t : Twin u v r r') : Twin u v (airApply r) (airApply r') := by
  unfold airApply
  simp only [t.one.1, t.two.1, ite_false]
  have c := t.same 0x0C (by decide)
  have f : Twin u v (if r 0x0C = 0 then r else fricApply (r 0x0C) r) (if r' 0x0C = 0 then r' else fricApply (r' 0x0C) r') := by
    rw [c]; split
    · exact t
    · exact t.fric rfl
  exact (f.mph.set 0x6FF (congrArg MphOut.a f.mph_of)).grav

theorem swim (t : Twin u v r r') : Twin u v (jumpSwimApply r) (jumpSwimApply r') := by
  have e : airFall r' = airFall r := by
    unfold airFall
    rw [t.same 0x9F (by decide), t.same 0x0A (by decide), t.same 0x0D (by decide), t.same 0x708 (by decide), t.same 0xCE (by decide), t.same 0x706 (by decide)]
  unfold jumpSwimApply jsPreApply
  rw [e]
  refine Twin.air ?_
  split
  · exact t.set 0x709 (t.same _ (by decide))
  · exact t

theorem fall (t : Twin u v r r') : Twin u v (fallingApply r) (fallingApply r') := by
  unfold fallingApply
  exact (t.set 0x709 (t.same _ (by decide))).air

theorem mv (t : Twin u v r r') : Twin u v (mvConc r) (mvConc r') := by
  have s : Twin u v (Ram.set r 0x789 0x18) (Ram.set r' 0x789 0x18) := t.set 0x789 rfl
  unfold mvConc
  rw [t.same 0x1D (by decide)]
  split
  · exact s.ground
  · split
    · exact s.swim
    · exact s.fall

theorem ctrl2 (t : Twin u v r r') : Twin u v (ctrl2Apply r) (ctrl2Apply r') := by
  refine t.of (fun i hi => ?_) rfl rfl
  unfold ctrl2Apply
  rw [t.same 0x754 (by decide), t.same 0x714 (by decide), t.same 0x57 (by decide), t.same i hi]

open Smb.Routine in
theorem scroll (t : Twin u v r r') : Twin u v (scrollApply r) (scrollApply r') := by
  have px : scrPxs r' = scrPxs r := by unfold scrPxs; rw [t.same 0x6FF (by decide), t.same 0x3A1 (by decide)]
  have s : scrolls r' = scrolls r := by unfold scrolls; rw [px, t.same 0x723 (by decide), t.same 0x755 (by decide), t.same 0x785 (by decide)]
  have am : scrAmt r' = scrAmt r := by unfold scrAmt; rw [px, t.same 0x755 (by decide)]
  have lx : scrLeftX r' = scrLeftX r := by unfold scrLeftX; rw [s, am, t.same 0x71C (by decide)]
  have lp : scrLeftPage r' = scrLeftPage r := by unfold scrLeftPage; rw [s, am, t.same 0x71C (by decide), t.same 0x71A (by decide)]
  have rx : scrRightX r' = scrRightX r := by unfold scrRightX; rw [s, lx, t.same 0x71D (by decide)]
  have rp : scrRightPage r' = scrRightPage r := by unfold scrRightPage; rw [s, lp, lx, t.same 0x71B (by decide)]
  have mid (i) (hi : i ≠ 0x0E) : scrMid r' i = scrMid r i := by
    unfold scrMid
    simp only [s, px, am, lx, lp, rx, rp, t.same 0x73D (by decide), t.same 0x778 (by decide), t.same i hi]
  have ox : objX (scrMid r') 0 = objX (scrMid r) 0 := mid 0x86 (by decide)
  have op : objPage (scrMid r') 0 = objPage (scrMid r) 0 := mid 0x6D (by decide)
  have gr : gxoR (scrMid r') 0 = gxoR (scrMid r) 0 := by unfold gxoR; rw [ox, op, mid 0x71D (by decide), mid 0x71B (by decide)]
  have gl : gxoL (scrMid r') 0 = gxoL (scrMid r) 0 := by unfold gxoL; rw [ox, op, mid 0x71C (by decide), mid 0x71A (by decide)]
  have gc : gxoCalled (scrMid r') 0 = gxoCalled (scrMid r) 0 := by
    unfold gxoCalled; rw [ox, op, gr, mid 0x71D (by decide), mid 0x71B (by decide), mid 0x71C (by decide), mid 0x71A (by decide)]
  have bi : scrBits r' = scrBits r := by unfold scrBits gxoBits; rw [gr, gl]
  have cl : clampLeft r' = clampLeft r := by unfold clampLeft; rw [bi]
  have cr : clampRight r' = clampRight r := by unfold clampRight; rw [bi]
  have cx : clampX r' = clampX r := by unfold clampX; rw [cl, lx, rx]
  have cp : clampPage r' = clampPage r := by unfold clampPage; rw [cl, lp, rx, rp]
  have st : stopsSpeed r' = stopsSpeed r := by unfold stopsSpeed; rw [cl, cr, t.same 0x0C (by decide)]
  have keep (q : Ram) : scrollApply q 0x0E = q 0x0E := by
    unfold scrollApply
    simp (config := { decide := true }) (disch := decide) only [Smb.Routine.scrollRam_frame]
    rfl
  refine t.of (fun i hi => ?_) (keep _) (keep _)
  unfold scrollApply scrollRam gxoRam
  simp only [bi, cl, cr, cx, cp, st, gc, gr, ox, mid 0x71D (by decide), mid 0x71C (by decide), mid i hi, t.same i hi]

theorem rel (t : Twin u v r r') : Twin u v (relApply r) (relApply r') := by
  refine t.of (fun i hi => ?_) rfl rfl
  unfold relApply
  rw [t.same 0xCE (by decide), t.same 0x86 (by decide), t.same 0x71C (by decide), t.same i hi]

/-- **His routine leaves twins of twins.** -/
theorem move (t : Twin u v r r') : Twin u v (moveRam r) (moveRam r') := by
  rw [moveRam_eq, moveRam_eq]
  exact t.source.xphys.mv.ctrl2.scroll.rel

end Twin

/-! ## In normal control instead -/

/-- The same state in normal control. -/
def freed (r : Ram) : Ram := Ram.set r 0x0E 8
theorem freed_same (r : Ram) {i : UInt16} (h : i ≠ 0x0E) : freed r i = r i := Ram.set_ne _ _ h
theorem freed_does (r : Ram) : freed r 0x0E = 8 := Ram.set_same _ _ _
theorem freed_twin {r : Ram} (h : r 0x0E ≠ 0x0B ∧ r 0x0E ≠ 7) : Twin (r 0x0E) 8 r (freed r) := ⟨fun _ hi => freed_same r hi, rfl, freed_does r, h, by decide⟩

/-- `$0E` is not one of his own cells. -/
theorem freed_drift (r : Ram) : Drift r (freed r) := .of_same fun a ha => freed_same r (by revert a; decide)

/-- **His routine, seen as in normal control.** -/
theorem Stepped.freed {c d : Ram} (h : Stepped c d) (S : Steer c) (n : c 0x0E ≠ 0x0B ∧ c 0x0E ≠ 7) : Stepped (freed c) (freed d) := by
  have t := (freed_twin n).move
  have ag := h.agree (steady h.dry S)
  refine ⟨fun a ha hw => ?_, ⟨(freed_same c (by decide)).trans h.dry.swim, (freed_same c (by decide)).trans h.dry.spring⟩, fun _ i hi => ?_⟩
  · by_cases e : a = 0x0E
    · rw [e, freed_does, freed_does]
    · rw [freed_same _ e, freed_same _ e]; exact h.same a ha hw
  · by_cases e : i = 0x0E
    · rw [e, freed_does]; exact t.does'.symm
    · rw [freed_same _ e, t.same i e]; exact ag i hi

#print axioms Twin.move
#print axioms Stepped.freed
end Smb.Level.Play
