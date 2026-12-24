import Smb.Level.Surface.PoleWalks
import Smb.Level.Play.Launch

/-!
# The movement of a real frame is a step `Treads`

`treads_move`: `moveRam` (`$B0E9` to `$B15A`, exact, `Level/Move.lean`) from a state `r` of normal control on land is a step `Round.Treads` from `footOf r`. The first half of
what a real frame has to give the collision's theorems (`walks_run`, `frame_run`); the other half is `Site`, the map. It asks that the screen's edges do not hold him:
he is 4 to 236 pixels from its left edge (`Inside`).
-/
namespace Smb.Level.Surface
open Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Stride
open Smb.Exec.PoleBase (sv)
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (mvC scC mvConc)
open Smb.Bound.Opening33 (X stepX stopped readX source raw)
open Smb.Exec.Launch (lrOf)

/-! ## Up and down -/

/-- A frame of the fall (`$1D` = 2). -/
theorem fall_air {r : Ram} (n : r 0x0E ≠ 0x0B) (one : r 0xB5 = 1) (hi : airHigh (airOf r) = true) :
    airOf (fallingApply r) = airMove (airOf r) true ∧ fallingApply r 0xB5 = 1 ∧ fallingApply r 0x1D = r 0x1D := by
  unfold fallingApply
  have s (i : UInt16) (h : i ≠ 0x709) : Ram.set r 0x709 (r 0x70A) i = r i := Ram.set_ne _ _ h
  have e : airOf (Ram.set r 0x709 (r 0x70A)) = { airOf r with g := r 0x70A } := by
    unfold airOf
    rw [s 0xCE (by decide), s 0x416 (by decide), s 0x9F (by decide), s 0x433 (by decide), s 0x70A (by decide), Ram.set_same]
  have := air_air (r := Ram.set r 0x709 (r 0x70A)) (by rw [s _ (by decide)]; exact n) (by rw [s _ (by decide)]; exact one) (by rw [e]; exact hi)
  rw [e, s 0x1D (by decide), s 0x70A (by decide), Ram.set_same] at this
  exact ⟨this.1, this.2⟩

theorem leap_airHigh (h : UInt16) (xa : UInt8) (k : 0x500 ≤ h) : airHigh (leap h xa) = true := by
  unfold airHigh leap cat tbl7 jumpClass
  simp only []
  bv_decide

theorem leap_up_w (h : UInt16) (xa : UInt8) : ¬ (leap h xa).w < 0x8000 := by
  unfold leap cat tbl7 jumpClass
  simp only []
  bv_decide

theorem up_9F {r : Ram} (h : ¬ (airOf r).w < 0x8000) : ¬ r 0x9F < 0x80 := fun k => h (by
  simp only [airOf, cat]
  generalize r 0x9F = a at *; generalize r 0x433 = b at *
  bv_decide)

/-- **His height behind the routine**, from any state of normal control on land. -/
theorem air_move {r : Ram} (d : Dry r) (h8 : r 0x0E = 8) (one : r 0xB5 = 1) (st : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2)
    (hi : r 0x1D ≠ 0 → airHigh (airOf r) = true) (page : r 0x1D = 0 → 0x500 ≤ (airOf r).p) :
    moveRam r 0xB5 = 1 ∧ moveRam r 0x1D = source r 0x1D ∧
      ((source r 0x1D = 0 ∧ r 0x1D = 0 ∧ airOf (moveRam r) = airOf r) ∨
       (source r 0x1D = 1 ∧ r 0x1D = 0 ∧ airOf (moveRam r) = airMove (leap (airOf r).p (r 0x700)) false) ∨
       (source r 0x1D = r 0x1D ∧ r 0x1D ≠ 0 ∧ airOf (moveRam r) ∈ airWays (airOf r))) := by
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
    rw [jump_frame _ _ (by decide), hq _ (by decide), h8]; decide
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
  have go (h1 : source r 0x1D = 1) (h5 : source r 0xB5 = 1) (hi : airHigh (airOf (source r)) = true) :
      moveRam r 0xB5 = 1 ∧ moveRam r 0x1D = 1 ∧ airOf (moveRam r) ∈ airWays (airOf (source r)) ∧
        airOf (moveRam r) = airMove (airOf (source r)) (airFall s) := by
    have a1 : s 0xB5 = 1 := (hs _ (by decide)).trans h5
    have a2 : airHigh (airOf s) = true := by rw [os]; exact hi
    have k := swim_air hE a1 a2
    have w := swim_ways hE a1 a2
    rw [os] at k w
    rw [oM, M _ (by decide), M _ (by decide), raw1 h1]
    exact ⟨k.2.1, k.2.2.trans ((hs _ (by decide)).trans h1), w, k.1⟩
  have go2 (h1 : source r 0x1D = 2) (h5 : source r 0xB5 = 1) (hi : airHigh (airOf (source r)) = true) :
      moveRam r 0xB5 = 1 ∧ moveRam r 0x1D = 2 ∧ airOf (moveRam r) = airMove (airOf (source r)) true := by
    have a1 : s 0xB5 = 1 := (hs _ (by decide)).trans h5
    have a2 : airHigh (airOf s) = true := by rw [os]; exact hi
    have k := fall_air hE a1 a2
    rw [os] at k
    rw [oM, M _ (by decide), M _ (by decide), raw2 h1]
    exact ⟨k.2.1, k.2.2.trans ((hs _ (by decide)).trans h1), k.1⟩
  have stay (h : (jumpInOf q).starts = false) : source r = q := by
    show jumpApply q = q
    unfold jumpApply; rw [h]; rfl
  by_cases r0 : r 0x1D = 0
  · cases hj : (jumpInOf q).starts
    · have e := stay hj
      have s0 : source r 0x1D = 0 := by rw [e, hq _ (by decide)]; exact r0
      have g (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0xB5] : List UInt16)) : moveRam r i = r i := by
        rw [M i h, raw0 s0, onGroundApply_keep _ _ (by revert i; decide), hs i (by revert i; decide), e, hq i (by revert i; decide)]
      exact ⟨(g _ (by decide)).trans one, ((g _ (by decide)).trans r0).trans s0.symm, .inl ⟨s0, r0, airOf_congr fun i hi => g i (by revert i; decide)⟩⟩
    · have eo : jumpStart (jumpInOf q) = ⟨tbl7 0x00 0x00 0x00 0x00 0x00 0x80 0x00 (jumpClass 0 0 (q 0x700)),
          tbl7 0x20 0x20 0x1E 0x28 0x28 0x0D 0x04 (jumpClass 0 0 (q 0x700)), tbl7 0x70 0x70 0x60 0x90 0x90 0x0A 0x09 (jumpClass 0 0 (q 0x700)),
          tbl7 0xFC 0xFC 0xFC 0xFB 0xFB 0xFE 0xFF (jumpClass 0 0 (q 0x700)), if q 0x754 = 0 then 0x01 else 0x80⟩ := by
        unfold jumpStart
        simp only [jumpInOf, hq 0x704 (by decide), d.swim, jumpClass_dry, ne_eq, not_true_eq_false, false_and, ite_false]
      have src := jump_set q hj
      change source r = _ at src
      have s1 : source r 0x1D = 1 := by rw [src]; rfl
      have s5 : source r 0xB5 = 1 := by rw [src]; exact (hq 0xB5 (by decide)).trans one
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
      have k := go s1 s5 (by rw [m]; exact leap_airHigh _ _ (page r0))
      have nf : airFall s = false := by
        have h9 : ¬ source r 0x9F < 0x80 := up_9F (by rw [m]; exact leap_up_w _ _)
        unfold airFall
        rw [hs 0x9F (by decide), hs 0x708 (by decide), hs 0xCE (by decide), hs 0x706 (by decide), s8, s6, decide_eq_false h9]
        simp
      rw [nf, m] at k
      exact ⟨k.1, k.2.1.trans s1.symm, .inr (.inl ⟨s1, r0, k.2.2.2⟩)⟩
  · have ns : (jumpInOf q).starts = false := by
      unfold JumpIn.starts jumpInOf
      simp only [hq 0x1D (by decide), hq 0x704 (by decide), d.swim]
      rcases st with h | h | h
      · exact absurd h r0
      · rw [h]; simp
      · rw [h]; simp
    have e := stay ns
    have sr : source r 0x1D = r 0x1D := by rw [e]; exact hq _ (by decide)
    have s5 : source r 0xB5 = 1 := by rw [e, hq _ (by decide)]; exact one
    have ha : airOf (source r) = airOf r := by rw [e]; exact oq
    rcases st with h | h | h
    · exact absurd h r0
    · have k := go (sr.trans h) s5 (by rw [ha]; exact hi r0)
      rw [ha] at k
      exact ⟨k.1, k.2.1.trans (sr.trans h).symm, .inr (.inr ⟨sr, r0, k.2.2.1⟩)⟩
    · have k := go2 (sr.trans h) s5 (by rw [ha]; exact hi r0)
      rw [ha] at k
      refine ⟨k.1, k.2.1.trans (sr.trans h).symm, .inr (.inr ⟨sr, r0, ?_⟩)⟩
      rw [k.2.2]
      refine List.mem_map.2 ⟨true, ?_, rfl⟩
      split <;> simp

/-! ## Along -/

/-- Between the screen's edges, so that neither holds him. -/
def Inside (r : Ram) : Prop := 4 ≤ (hc r).D ∧ (hc r).D ≤ 236

def sv32 (v : UInt8) : UInt32 := if v < 128 then v.toUInt32 else v.toUInt32 - 256
def at32 (a : HC) : UInt32 := a.P.toUInt32 * 256 + a.sub.toUInt32

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem inside_c (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (i : 4 ≤ a.D ∧ a.D ≤ 236) :
    let b := scC (mvC a v) lock lr
    b.spd = v ∧ at32 b = at32 a + 16 * sv32 v ∧ 1 ≤ b.D ∧ b.D ≤ 239 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, at32, sv32, HC.P, HC.L, HC.R, pos16]
  bv_decide

theorem sv_16 (v : UInt8) : speedOk v = true → ((at32 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).toNat = 0) ∧ (-640 ≤ 16 * sv v ∧ 16 * sv v ≤ 640) ∧
    ((sv32 v).toNat : Int) = if v < 128 then sv v else sv v + 4294967296 := by
  have : ∀ n : Nat, n < 256 → speedOk n.toUInt8 = true → ((at32 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).toNat = 0) ∧
      (-640 ≤ 16 * sv n.toUInt8 ∧ 16 * sv n.toUInt8 ≤ 640) ∧ ((sv32 n.toUInt8).toNat : Int) = if n.toUInt8 < 128 then sv n.toUInt8 else sv n.toUInt8 + 4294967296 := by native_decide
  have h := this v.toNat v.toNat_lt
  rwa [show v.toNat.toUInt8 = v from UInt8.ofNat_toNat] at h

theorem at32_place (r : Ram) : ((at32 (hc r)).toNat : Int) = placeR r := by
  have p : (hc r).P.toNat = (r 0x6D).toNat * 256 + (r 0x86).toNat := by
    show (pos16 (r 0x6D) (r 0x86)).toNat = _
    generalize r 0x6D = a; generalize r 0x86 = b
    have h1 := a.toNat_lt; have h2 := b.toNat_lt
    unfold pos16
    rw [show (a.toUInt16 <<< 8 ||| b.toUInt16 : UInt16) = a.toUInt16 * 256 + b.toUInt16 by bv_decide]
    simp [UInt16.toNat_add, UInt16.toNat_mul]; omega
  have h1 := (r 0x6D).toNat_lt; have h2 := (r 0x86).toNat_lt; have h3 := (r 0x400).toNat_lt
  unfold at32 placeR
  rw [UInt32.toNat_add, UInt32.toNat_mul]
  simp only [UInt16.toNat_toUInt32, UInt8.toNat_toUInt32, p, show (hc r).sub = r 0x400 from rfl, show (256 : UInt32).toNat = 256 from rfl]
  omega

/-- **His place behind the routine**: exactly his speed further, and the speed is the routine's. -/
theorem place_move {r : Ram} (spring : r 0x70E = 0) (ok : speedOk (r 0x57) = true) (e : edge (hc r) = true) (world : (hc r).L < 0xFF00) (i : Inside r) :
    moveRam r 0x57 = speed r ∧ placeR (moveRam r) = placeR r + 16 * sv (speed r) ∧ 1 ≤ (hc (moveRam r)).D ∧ (hc (moveRam r)).D ≤ 239 := by
  obtain ⟨lock, lr, h⟩ := hc_move spring
  have ok' := speed_ok ok
  have k := inside_c (hc r) (speed r) lock lr ok' e world i
  simp only at k
  rw [← h] at k
  refine ⟨k.1, ?_, k.2.2⟩
  rw [← at32_place, ← at32_place, k.2.1]
  obtain ⟨_, b, c⟩ := sv_16 (speed r) ok'
  have n := (at32 (hc r)).toNat_lt
  have d1 : (at32 (hc r)).toNat < 65536 * 256 := by
    have h1 := (r 0x6D).toNat_lt; have h2 := (r 0x86).toNat_lt; have h3 := (r 0x400).toNat_lt
    have := at32_place r; unfold placeR at this; omega
  have d2 : 1024 ≤ (at32 (hc r)).toNat := by
    have : 1024 ≤ at32 (hc r) := by
      have i := i; have w := world
      unfold Inside at i
      unfold at32
      generalize hc r = a at *
      obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
      simp only [HC.L, HC.P, HC.D, pos16] at *
      bv_decide
    exact UInt32.le_iff_toNat_le.1 this
  rw [UInt32.toNat_add, UInt32.toNat_mul]
  simp only [show (16 : UInt32).toNat = 16 from rfl]
  split at c <;> omega

/-! ## The step -/

/-- **The movement of a real frame is a step `Treads`**, and `readX` behind it is what `walks_run` asks for. -/
theorem treads_move {r : Ram} (d : Dry r) (h8 : r 0x0E = 8) (one : r 0xB5 = 1) (land : r 0x74E ≠ 0) (st : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2)
    (hi : r 0x1D ≠ 0 → airHigh (airOf r) = true ∧ ((airOf r).w < 0x8000 → (airOf r).w < 0x7000)) (page : r 0x1D = 0 → 0x500 ≤ (airOf r).p)
    (ok : speedOk (r 0x57) = true) (e : edge (hc r) = true) (world : (hc r).L < 0xFF00) (i : Inside r) :
    ∃ y : X, readX (moveRam r) = stopped y y.v ∧ Round.Treads (footOf r) y (placeR (moveRam r)) (airOf (moveRam r)) := by
  obtain ⟨v, pl, _⟩ := place_move d.spring ok e world i
  obtain ⟨c490, c74E, c0E, c783, c0A, c0C, cg, _⟩ := source_cells r h8
  have step := Smb.Bound.Opening33.read_raw (source r)
  rw [Stride.source_x, c74E, c0E, h8] at step
  refine ⟨readX (raw (source r)), by rw [x_move, v]; rfl, ?_⟩
  have sp : speed r = (readX (raw (source r))).v := rfl
  rw [pl, sp]
  rcases (air_move d h8 one st (fun h => (hi h).1) page).2.2 with ⟨a, b, z⟩ | ⟨a, b, z⟩ | ⟨a, b, z⟩
  · rw [z]
    refine .ground (sb := source r 0x6FC) (timer := source r 0x783) (coll := source r 0x490) land b ?_
    rw [step, a, (cg a).2, c0A]; rfl
  · rw [z]
    exact .jump land c0C b (by rw [a]; decide) (page b) step
  · exact .flight land c0C b (by rw [a]; exact b) (hi b).1 (hi b).2 step z

#print axioms treads_move
end Smb.Level.Surface
