import Smb.Level.Surface.PoleMove
import Smb.Level.Size

/-!
# His height behind his routine, wherever he is

`air_move` of `PoleMove` without its conditions on the height: a jump or a fall may leave the page at the top of the screen or below it. Then the page byte `$B5` changes,
of which nothing is said here; the cells of `airOf` go on modulo `$10000`.
-/
namespace Smb.Level.Surface.Falling
open Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Stride Smb.Level.Surface
open Smb.Bound.SpeedPlay (mvC scC mvConc grav_frame fric_frame)
open Smb.Bound.Opening33 (X stepX stopped readX source raw)

theorem grav_any (c m v f h g : UInt8) :
    let pos := (((h.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| m.toUInt32) + Smb.Routine.sext16 ((v.toUInt16 <<< 8) ||| f.toUInt16)) &&& 0xFFFFFF
    let vel := Smb.Routine.gravityVel 0 g 0 4 ((v.toUInt16 <<< 8) ||| f.toUInt16)
    cat (pos >>> 8).toUInt8 pos.toUInt8 = cat c m + cat v f ∧
      cat (vel >>> 8).toUInt8 vel.toUInt8 = Smb.Routine.gravityVel 0 g 0 4 (cat v f) := by
  simp only [cat, Smb.Routine.sext16, Smb.Routine.gravityVel] at *
  refine ⟨?_, ?_⟩ <;> bv_decide

theorem grav_to (r : Ram) :
    airOf (gravApply r) = ⟨(airOf r).p + (airOf r).w, Smb.Routine.gravityVel 0 (r 0x709) 0 4 (airOf r).w, r 0x709, r 0x70A⟩ := by
  obtain ⟨k1, k3⟩ := grav_any (r 0xCE) (r 0x416) (r 0x9F) (r 0x433) (r 0xB5) (r 0x709)
  have e9 : gravApply r 0x709 = r 0x709 := grav_frame _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have eA : gravApply r 0x70A = r 0x70A := grav_frame _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold airOf
  rw [e9, eA]
  exact (AirS.mk.injEq ..).mpr ⟨k1, k3, rfl, rfl⟩

theorem air_to {r : Ram} (n : r 0x0E ≠ 0x0B) :
    airOf (airApply r) = ⟨(airOf r).p + (airOf r).w, Smb.Routine.gravityVel 0 (r 0x709) 0 4 (airOf r).w, r 0x709, r 0x70A⟩ ∧ airApply r 0x1D = r 0x1D := by
  let r1 := if r 0x0C = 0 then r else fricApply (r 0x0C) r
  let r2 := (mphApply r1).set 0x6FF (mphOf r1).a
  have k (i : UInt16) (h : i ∉ ([0x705, 0x57, 0x700, 0x400, 0x86, 0x6D, 0x6FF] : List UInt16)) : r2 i = r i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [r2]
    rw [Ram.set_ne _ _ h.2.2.2.2.2.2, mphApply_frame _ _ h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1]
    simp only [r1]; split
    · rfl
    · exact fric_frame _ _ _ h.1 h.2.1 h.2.2.1
  have e : airApply r = gravApply r2 := by
    show gravApply (if r 0x0E = 0x0B then r2.set 0x709 0x28 else r2) = _
    rw [ite_eq_right n]
  have o : airOf r2 = airOf r := airOf_congr fun i hi => k i (by revert i; decide)
  have g := grav_to r2
  rw [o, k 0x709 (by decide), k 0x70A (by decide)] at g
  rw [e]
  refine ⟨g, ?_⟩
  rw [grav_frame _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k _ (by decide)

theorem fall_to {r : Ram} (n : r 0x0E ≠ 0x0B) : airOf (fallingApply r) = airMove (airOf r) true ∧ fallingApply r 0x1D = r 0x1D := by
  unfold fallingApply
  have s (i : UInt16) (h : i ≠ 0x709) : Ram.set r 0x709 (r 0x70A) i = r i := Ram.set_ne _ _ h
  have e : airOf (Ram.set r 0x709 (r 0x70A)) = { airOf r with g := r 0x70A } := by
    unfold airOf
    rw [s 0xCE (by decide), s 0x416 (by decide), s 0x9F (by decide), s 0x433 (by decide), s 0x70A (by decide), Ram.set_same]
  have := air_to (r := Ram.set r 0x709 (r 0x70A)) (by rw [s _ (by decide)]; exact n)
  rw [e, s 0x1D (by decide), s 0x70A (by decide), Ram.set_same] at this
  exact this

theorem swim_to {r : Ram} (n : r 0x0E ≠ 0x0B) : airOf (jumpSwimApply r) = airMove (airOf r) (airFall r) ∧ jumpSwimApply r 0x1D = r 0x1D := by
  cases h : airFall r
  · unfold jumpSwimApply jsPreApply
    simp only [h, Bool.false_eq_true, ite_false]
    exact air_to n
  · have := fall_to n
    unfold jumpSwimApply jsPreApply
    simp only [h, ite_true]
    exact this

theorem swim_in {r : Ram} (n : r 0x0E ≠ 0x0B) : airOf (jumpSwimApply r) ∈ airWays (airOf r) := by
  rw [(swim_to n).1]
  refine List.mem_map.2 ⟨_, ?_, rfl⟩
  split
  · rename_i h; rw [airFall_down h]; exact List.mem_cons_self
  · cases airFall r <;> simp

theorem true_in (a : AirS) : airMove a true ∈ airWays a := List.mem_map.2 ⟨true, by split <;> simp, rfl⟩

/-- **His height behind the routine**: he stands, jumps, or goes on in the air. -/
theorem air_goes {r : Ram} (d : Dry r) (n : r 0x0E ≠ 0x0B) (st : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) :
    (r 0x1D = 0 ∧ moveRam r 0x1D = 0 ∧ airOf (moveRam r) = airOf r) ∨
    (r 0x1D = 0 ∧ moveRam r 0x1D = 1 ∧ airOf (moveRam r) = airMove (leap (airOf r).p (r 0x700)) false) ∨
    (r 0x1D ≠ 0 ∧ moveRam r 0x1D = r 0x1D ∧ airOf (moveRam r) ∈ airWays (airOf r)) := by
  let q : Ram := crouchApply (ctrlInApply r)
  have hq (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0xB5, 0x704, 0x0E, 0x70E, 0x700] : List UInt16)) : q i = r i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) [q, crouchApply, ctrlInApply]
  have M (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0xB5] : List UInt16)) := move_up r i h
  let s := Ram.set (xPhysApply (source r)) 0x789 0x18
  have hs (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0xB5, 0x0E, 0x708, 0x706] : List UInt16)) : s i = source r i := by
    refine (Ram.set_ne _ _ (by revert i; decide)).trans (phys_frame _ _ (by revert i; decide))
  have hE : s 0x0E ≠ 0x0B := by
    rw [hs _ (by decide)]
    show jumpApply q 0x0E ≠ 0x0B
    rw [jump_frame _ _ (by decide), hq _ (by decide)]; exact n
  have raw0 (h : source r 0x1D = 0) : raw (source r) = onGroundApply s := by
    show mvConc (xPhysApply (source r)) = _
    unfold mvConc
    rw [phys_frame _ _ (by decide), ite_eq_left h]
  have raw1 (h : source r 0x1D = 1) : raw (source r) = jumpSwimApply s := by
    show mvConc (xPhysApply (source r)) = _
    unfold mvConc
    rw [phys_frame _ _ (by decide), h]; rfl
  have raw2 (h : source r 0x1D = 2) : raw (source r) = fallingApply s := by
    show mvConc (xPhysApply (source r)) = _
    unfold mvConc
    rw [phys_frame _ _ (by decide), h]; rfl
  have os : airOf s = airOf (source r) := airOf_congr fun i hi => hs i (by revert i; decide)
  have oq : airOf q = airOf r := airOf_congr fun i hi => hq i (by revert i; decide)
  have oM : airOf (moveRam r) = airOf (raw (source r)) := airOf_congr fun i hi => M i (by revert i; decide)
  have s1D : s 0x1D = source r 0x1D := hs _ (by decide)
  have stay (h : (jumpInOf q).starts = false) : source r = q := by
    show jumpApply q = q
    unfold jumpApply; rw [h]; rfl
  by_cases r0 : r 0x1D = 0
  · cases hj : (jumpInOf q).starts
    · have e := stay hj
      have s0 : source r 0x1D = 0 := by rw [e, hq _ (by decide)]; exact r0
      have g (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0xB5] : List UInt16)) : moveRam r i = r i := by
        rw [M i h, raw0 s0, onGroundApply_keep _ _ (by revert i; decide), hs i (by revert i; decide), e, hq i (by revert i; decide)]
      exact .inl ⟨r0, (g _ (by decide)).trans r0, airOf_congr fun i hi => g i (by revert i; decide)⟩
    · have eo : jumpStart (jumpInOf q) = ⟨tbl7 0x00 0x00 0x00 0x00 0x00 0x80 0x00 (jumpClass 0 0 (q 0x700)),
          tbl7 0x20 0x20 0x1E 0x28 0x28 0x0D 0x04 (jumpClass 0 0 (q 0x700)), tbl7 0x70 0x70 0x60 0x90 0x90 0x0A 0x09 (jumpClass 0 0 (q 0x700)),
          tbl7 0xFC 0xFC 0xFC 0xFB 0xFB 0xFE 0xFF (jumpClass 0 0 (q 0x700)), if q 0x754 = 0 then 0x01 else 0x80⟩ := by
        unfold jumpStart
        simp only [jumpInOf, hq 0x704 (by decide), d.swim, jumpClass_dry, ne_eq, not_true_eq_false, false_and, ite_false]
      have src := jump_set q hj
      change source r = _ at src
      have s1 : source r 0x1D = 1 := by rw [src]; rfl
      have s8 : source r 0x708 = source r 0xCE := by rw [src]; rfl
      have s6 : source r 0x706 = 1 := by rw [src]; rfl
      have m : airOf (source r) = leap (airOf r).p (r 0x700) := by
        have e : airOf (source r) = ⟨cat (q 0xCE) 0, cat (jumpStart (jumpInOf q)).ySpeed (jumpStart (jumpInOf q)).ymf,
            (jumpStart (jumpInOf q)).vf, (jumpStart (jumpInOf q)).vfd⟩ := by rw [src]; rfl
        rw [e, eo, hq 0xCE (by decide), hq 0x700 (by decide)]
        have : cat (r 0xCE) 0 = (airOf r).p &&& 0xFF00 := by
          simp only [airOf, cat]
          generalize r 0xCE = a; generalize r 0x416 = b
          bv_decide
        rw [this]; rfl
      have k := swim_to hE
      have nf : airFall s = false := by
        have h9 : ¬ source r 0x9F < 0x80 := up_9F (by rw [m]; exact leap_up_w _ _)
        unfold airFall
        rw [hs 0x9F (by decide), hs 0x708 (by decide), hs 0xCE (by decide), hs 0x706 (by decide), s8, s6, decide_eq_false h9]
        simp
      rw [nf, os, m, s1D, ← raw1 s1] at k
      exact .inr (.inl ⟨r0, by rw [M _ (by decide), k.2, s1], oM.trans k.1⟩)
  · have ns : (jumpInOf q).starts = false := by
      unfold JumpIn.starts jumpInOf
      simp only [hq 0x1D (by decide), hq 0x704 (by decide), d.swim]
      rcases st with h | h | h
      · exact absurd h r0
      · rw [h]; simp
      · rw [h]; simp
    have e := stay ns
    have sr : source r 0x1D = r 0x1D := by rw [e]; exact hq _ (by decide)
    have ha : airOf (source r) = airOf r := by rw [e]; exact oq
    refine .inr (.inr ⟨r0, ?_⟩)
    rcases st with h | h | h
    · exact absurd h r0
    · have k := swim_in hE
      have k2 := (swim_to hE).2
      rw [os, ha, ← raw1 (sr.trans h)] at k
      rw [← raw1 (sr.trans h)] at k2
      exact ⟨by rw [M _ (by decide), k2, s1D, sr], oM ▸ k⟩
    · have k := fall_to hE
      rw [os, ha, ← raw2 (sr.trans h)] at k
      exact ⟨by rw [M _ (by decide), k.2, s1D, sr], by rw [oM, k.1]; exact true_in _⟩

/-- **While his size changes** he does not move, but a jump may start. -/
theorem air_sizes {r : Ram} (d : Dry r) (st : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) :
    (sizeRam r 0x1D = r 0x1D ∧ airOf (sizeRam r) = airOf r) ∨
    (r 0x1D = 0 ∧ sizeRam r 0x1D = 1 ∧ airOf (sizeRam r) = leap (airOf r).p (r 0x700)) := by
  let q : Ram := crouchApply (ctrlInApply r)
  have hq (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0x704, 0x700] : List UInt16)) : q i = r i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) [q, crouchApply, ctrlInApply]
  have M (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D] : List UInt16)) : sizeRam r i = source r i := by
    refine Eq.trans ?_ (phys_frame (source r) i (by revert i; decide))
    show relApply (scrollApply (ctrl2Apply (xPhysApply (source r)))) i = _
    unfold scrollApply
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
        rfl
  have oM : airOf (sizeRam r) = airOf (source r) := airOf_congr fun i hi => M i (by revert i; decide)
  have oq : airOf q = airOf r := airOf_congr fun i hi => hq i (by revert i; decide)
  cases hj : (jumpInOf q).starts
  · have e : source r = q := by
      show jumpApply q = q
      unfold jumpApply; rw [hj]; rfl
    exact .inl ⟨by rw [M _ (by decide), e, hq _ (by decide)], by rw [oM, e, oq]⟩
  · have r0 : r 0x1D = 0 := by
      have ns := hj
      unfold JumpIn.starts jumpInOf at ns
      simp only [hq 0x1D (by decide), hq 0x704 (by decide), d.swim] at ns
      rcases st with h | h | h
      · exact h
      · rw [h] at ns; simp at ns
      · rw [h] at ns; simp at ns
    have eo : jumpStart (jumpInOf q) = ⟨tbl7 0x00 0x00 0x00 0x00 0x00 0x80 0x00 (jumpClass 0 0 (q 0x700)),
        tbl7 0x20 0x20 0x1E 0x28 0x28 0x0D 0x04 (jumpClass 0 0 (q 0x700)), tbl7 0x70 0x70 0x60 0x90 0x90 0x0A 0x09 (jumpClass 0 0 (q 0x700)),
        tbl7 0xFC 0xFC 0xFC 0xFB 0xFB 0xFE 0xFF (jumpClass 0 0 (q 0x700)), if q 0x754 = 0 then 0x01 else 0x80⟩ := by
      unfold jumpStart
      simp only [jumpInOf, hq 0x704 (by decide), d.swim, jumpClass_dry, ne_eq, not_true_eq_false, false_and, ite_false]
    have src := jump_set q hj
    change source r = _ at src
    have s1 : source r 0x1D = 1 := by rw [src]; rfl
    have m : airOf (source r) = leap (airOf r).p (r 0x700) := by
      have e : airOf (source r) = ⟨cat (q 0xCE) 0, cat (jumpStart (jumpInOf q)).ySpeed (jumpStart (jumpInOf q)).ymf,
          (jumpStart (jumpInOf q)).vf, (jumpStart (jumpInOf q)).vfd⟩ := by rw [src]; rfl
      rw [e, eo, hq 0xCE (by decide), hq 0x700 (by decide)]
      have : cat (r 0xCE) 0 = (airOf r).p &&& 0xFF00 := by
        simp only [airOf, cat]
        generalize r 0xCE = a; generalize r 0x416 = b
        bv_decide
      rw [this]; rfl
    exact .inr ⟨r0, (M _ (by decide)).trans s1, oM.trans m⟩

#print axioms air_goes
#print axioms air_sizes
end Smb.Level.Surface.Falling
