import Smb.Level.Surface.StrollSteps

/-!
# A movement of the walk to the castle: his height, and his place more exactly

`auto_sink`: on the ground his height stays, in the air he sinks by `$9F` pixels or one more. `gentle` holds of a fall that began at rest: `$9F` never gets above 4, so
from above a floor he comes no deeper than 4 pixels into it, and lands (`LandPlyr` asks for less than 5).

`clear_c`: he does not go back, and the scroll goes no further than he. Nothing here is about one level but the pixels.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Model.Play
open Smb.Bound.SpeedPlay (mvConc mvC scC fric_frame grav_frame hc_relApply hc_scroll hc_ctrl2Apply hc_mvConc hc_xPhysApply)
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (X readX stepX stopped raw source)

/-! ## His height -/

/-- The speeds of a fall that began at rest: `v`, its fraction `f`, and the pull `d`. Never above 4. -/
def gentle (v f d : UInt8) : Bool :=
  (d == 0 || d == 0x28 || d == 0x60 || d == 0x70) && (v ≤ 3 || v == 4 && f < 0x80) ||
  d == 0x90 && (v == 0 && (f == 0 || f == 0x90) || v == 1 && (f == 0x20 || f == 0xB0) || v == 2 && (f == 0x40 || f == 0xD0) || v == 3 && (f == 0x60 || f == 0xF0) || v == 4 && f == 0)

theorem gentle_rest {v f d : UInt8} (h : gentle v f d = true) : gentle 0 0 d = true ∧ v ≤ 4 := by unfold gentle at *; constructor <;> bv_decide

theorem gentle_next (v f d : UInt8) (h : gentle v f d = true) :
    let w := Smb.Routine.gravityVel 0 d 0 4 ((v.toUInt16 <<< 8) ||| f.toUInt16)
    gentle (w >>> 8).toUInt8 w.toUInt8 d = true := by
  simp only [gentle, Smb.Routine.gravityVel] at *
  bv_decide

/-- How far he goes down in one movement, and he stays on the page. -/
theorem gentle_by (c m v f : UInt8) (v4 : v ≤ 4) (low : c ≤ 0xF0) :
    let p := ((((1 : UInt8).toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| m.toUInt32) + Smb.Routine.sext16 ((v.toUInt16 <<< 8) ||| f.toUInt16)) &&& 0xFFFFFF
    (p >>> 16).toUInt8 = 1 ∧ ((p >>> 8).toUInt8 = c + v ∨ (p >>> 8).toUInt8 = c + v + 1) := by
  simp only [Smb.Routine.sext16]
  bv_decide

/-- The cells of his fall. -/
def droopCells : List UInt16 := [0xCE, 0xB5, 0x416, 0x9F, 0x433, 0x70A, 0x1D]

theorem auto_source (r : Ram) (e5 : r 0x0E = 5) (dry : r 0x74E ≠ 0) (pad : r 0x6FC = 1) : ∀ i ∈ droopCells, source r i = r i := by
  have e : (r 0x0E == 0x0B) = false := by rw [e5]; decide
  have l : (r 0x74E == 0) = false := beq_eq_false_iff_ne.mpr dry
  have joy : ctrlInJoy r = 1 := by simp [ctrlInJoy, ctrlInClear, l, pad]
  have a0 : crouchApply (ctrlInApply r) 0x0A = 0 := by
    have h : crouchApply (ctrlInApply r) 0x0A = ctrlInJoy r &&& 0xC0 := by simp (config := { decide := true }) [crouchApply, ctrlInApply, e]
    rw [h, joy]; rfl
  have s : source r = crouchApply (ctrlInApply r) := by
    show jumpApply (crouchApply (ctrlInApply r)) = _
    unfold jumpApply
    have : (jumpInOf (crouchApply (ctrlInApply r))).starts = false := by simp [jumpInOf, JumpIn.starts, a0]
    simp [this]
  rw [s]
  intro i hi
  simp only [droopCells, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) [crouchApply, ctrlInApply]

theorem move_sink (r : Ram) : ∀ i ∈ droopCells, moveRam r i = mvConc (xPhysApply (source r)) i := by
  intro i hi
  rw [moveRam_eq]
  show relApply (scrollApply (ctrl2Apply (mvConc (xPhysApply (source r))))) i = _
  generalize mvConc (xPhysApply (source r)) = q
  unfold scrollApply
  simp only [droopCells, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
      rfl

theorem air_sink {r : Ram} (n : r 0x0E ≠ 0x0B) (one : r 0xB5 = 1) (low : r 0xCE ≤ 0xF0) (s : gentle (r 0x9F) (r 0x433) (r 0x70A) = true) (hd : r 0x709 = r 0x70A) :
    let e := airApply r
    e 0xB5 = 1 ∧ (e 0xCE = r 0xCE + r 0x9F ∨ e 0xCE = r 0xCE + r 0x9F + 1) ∧ gentle (e 0x9F) (e 0x433) (e 0x70A) = true ∧ e 0x1D = r 0x1D := by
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
  have k1 := k 0xCE (by decide); have k2 := k 0xB5 (by decide); have k3 := k 0x416 (by decide); have k4 := k 0x9F (by decide)
  have k5 := k 0x433 (by decide); have k6 := k 0x70A (by decide); have k7 := k 0x709 (by decide); have k8 := k 0x1D (by decide)
  have g (i : UInt16) (h : i ∈ ([0x70A, 0x1D] : List UInt16)) : gravApply r2 i = r i := by
    rw [grav_frame _ _ (by revert i; decide) (by revert i; decide) (by revert i; decide) (by revert i; decide) (by revert i; decide)]
    exact k i (by revert i; decide)
  have by_ := gentle_by (r 0xCE) (r 0x416) (r 0x9F) (r 0x433) (gentle_rest s).2 low
  have nx := gentle_next _ _ _ s
  simp only at by_ nx ⊢
  rw [e, g 0x70A (by decide), g 0x1D (by decide)]
  have pB : gravApply r2 0xB5 = ((((((r2 0xB5).toUInt32 <<< 16) ||| ((r2 0xCE).toUInt32 <<< 8) ||| (r2 0x416).toUInt32) + Smb.Routine.sext16 (((r2 0x9F).toUInt16 <<< 8) ||| (r2 0x433).toUInt16)) &&& 0xFFFFFF) >>> 16).toUInt8 := rfl
  have pC : gravApply r2 0xCE = ((((((r2 0xB5).toUInt32 <<< 16) ||| ((r2 0xCE).toUInt32 <<< 8) ||| (r2 0x416).toUInt32) + Smb.Routine.sext16 (((r2 0x9F).toUInt16 <<< 8) ||| (r2 0x433).toUInt16)) &&& 0xFFFFFF) >>> 8).toUInt8 := rfl
  have a : gravApply r2 0x9F = (Smb.Routine.gravityVel 0 (r2 0x709) 0 4 (((r2 0x9F).toUInt16 <<< 8) ||| (r2 0x433).toUInt16) >>> 8).toUInt8 := rfl
  have b : gravApply r2 0x433 = (Smb.Routine.gravityVel 0 (r2 0x709) 0 4 (((r2 0x9F).toUInt16 <<< 8) ||| (r2 0x433).toUInt16)).toUInt8 := rfl
  rw [pB, pC, a, b, k1, k2, k3, k4, k5, k7, one, hd]
  exact ⟨by_.1, by_.2, nx, rfl⟩

/-- **His height behind his routine on the walk to the castle**: on the ground it stays, in the air he gentle by `$9F` pixels or one more. -/
theorem auto_sink {r : Ram} (e5 : r 0x0E = 5) (dry : r 0x74E ≠ 0) (pad : r 0x6FC = 1) (one : r 0xB5 = 1) (low : r 0xCE ≤ 0xF0)
    (s : gentle (r 0x9F) (r 0x433) (r 0x70A) = true) (st : r 0x1D = 0 ∨ r 0x1D = 2) :
    let e := moveRam r
    e 0xB5 = 1 ∧ gentle (e 0x9F) (e 0x433) (e 0x70A) = true ∧ e 0x1D = r 0x1D ∧
      ((r 0x1D = 0 ∧ e 0xCE = r 0xCE ∧ e 0x9F = r 0x9F) ∨ e 0xCE = r 0xCE + r 0x9F ∨ e 0xCE = r 0xCE + r 0x9F + 1) := by
  have so := auto_source r e5 dry pad
  obtain ⟨_, _, c3, _⟩ := auto_cells r e5 dry pad
  let q := Ram.set (xPhysApply (source r)) 0x789 0x18
  have hq {i : UInt16} (h : i ∈ droopCells) : q i = r i := by
    have c : ∀ i ∈ droopCells, i ≠ 0x789 ∧ i ∉ ([0x450, 0x456, 0x702, 0x701, 0x783] : List UInt16) := by decide
    exact (Ram.set_ne _ _ (c i h).1).trans ((phys_frame _ _ (c i h).2).trans (so i h))
  have h1D : xPhysApply (source r) 0x1D = r 0x1D := (phys_frame _ _ (by decide)).trans (so _ (by decide))
  have m {i : UInt16} (h : i ∈ droopCells) := move_sink r i h
  simp only
  rw [m (i := 0xB5) (by decide), m (i := 0x9F) (by decide), m (i := 0x433) (by decide), m (i := 0x70A) (by decide), m (i := 0x1D) (by decide), m (i := 0xCE) (by decide)]
  unfold mvConc
  rw [h1D]
  rcases st with z | z
  · rw [ite_eq_left z]
    have k {i : UInt16} (h : i ∈ droopCells) : onGroundApply q i = r i :=
      (onGroundApply_keep _ _ (by revert h; revert i; decide)).trans (hq h)
    change onGroundApply q 0xB5 = 1 ∧ gentle (onGroundApply q 0x9F) (onGroundApply q 0x433) (onGroundApply q 0x70A) = true ∧ onGroundApply q 0x1D = _ ∧
      ((_ ∧ onGroundApply q 0xCE = _ ∧ onGroundApply q 0x9F = _) ∨ _)
    rw [k (i := 0xB5) (by decide), k (i := 0x9F) (by decide), k (i := 0x433) (by decide), k (i := 0x70A) (by decide), k (i := 0x1D) (by decide), k (i := 0xCE) (by decide)]
    exact ⟨one, s, rfl, .inl ⟨z, rfl, rfl⟩⟩
  · rw [ite_eq_right (by rw [z]; decide), ite_eq_right (by rw [z]; decide)]
    let q' := Ram.set q 0x709 (q 0x70A)
    have k {i : UInt16} (h : i ∈ droopCells) : q' i = r i := (Ram.set_ne _ _ (by revert h; revert i; decide)).trans (hq h)
    have k9 : q' 0x709 = q' 0x70A := (Ram.set_same _ _ _).trans (Ram.set_ne _ _ (by decide)).symm
    have kE : q' 0x0E ≠ 0x0B := by
      have : q' 0x0E = source r 0x0E := (Ram.set_ne _ _ (by decide)).trans ((Ram.set_ne _ _ (by decide)).trans (phys_frame _ _ (by decide)))
      rw [this, c3]; decide
    have a := air_sink kE ((k (by decide)).trans one) (by rw [k (by decide)]; exact low) (by rw [k (by decide), k (by decide), k (by decide)]; exact s) k9
    simp only at a
    rw [k (i := 0xCE) (by decide), k (i := 0x9F) (by decide), k (i := 0x1D) (by decide)] at a
    change airApply q' 0xB5 = 1 ∧ gentle (airApply q' 0x9F) (airApply q' 0x433) (airApply q' 0x70A) = true ∧ airApply q' 0x1D = _ ∧ (_ ∨ airApply q' 0xCE = _ ∨ airApply q' 0xCE = _)
    exact ⟨a.1, a.2.2.1, a.2.2.2, .inr a.2.1⟩

/-! ## His place -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- **His place behind his movement**, up to pixel `$CC2`: he does not go back, the screen goes no further than he, and he stands still on pixel `$C6D` only if he did before. -/
theorem clear_c (a : HC) (v lock : UInt8) (ok : v ≤ 0x28) (e : edge a = true) (s : shown a = true) (lo : 0xC6B ≤ a.P) (d : a.D < 0xF0) (left : 0xB80 ≤ a.L) (hi : a.P < 0xCC0)
    (beside : a.P = 0xC6D → 1 ≤ v) :
    let b := Smb.Bound.SpeedPlay.scC (Smb.Bound.SpeedPlay.mvC a v) lock 1
    a.P ≤ b.P ∧ b.P ≤ 0xCC2 ∧ a.L ≤ b.L ∧ b.L - a.L ≤ b.P - a.P ∧ b.D < 0xF0 ∧ (b.P = 0xC6D → 1 ≤ b.spd) ∧ (b.spd = v ∨ b.spd = 0) := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, HC.L, HC.P, HC.D, HC.R, Smb.Bound.SpeedLink.pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [Smb.Bound.SpeedPlay.scC, Smb.Bound.SpeedPlay.mvC, movePlayerHorizontally, HC.P, HC.L, HC.R, Smb.Bound.SpeedLink.pos16]
  bv_decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- With Right held a man who goes to the right does not stop. -/
theorem onward_goes (x : X) (st coll area : UInt8) (hc : coll &&& 1 = 1) (hv : x.v ≤ 0x28) (h : 1 ≤ x.v) (h1 : x.md = 1) : 1 ≤ (stepX x st 1 area 0 0 5 1 coll).v := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [stepX, xPhysics, animSpeed, imposeFriction, tbl3, bne] at *
  bv_decide

theorem clear_near (a : HC) (s : shown a = true) (lo : 0xC6B ≤ a.P) (w : a.P < 0xFF00) (h : q32 a < 835584) : a.P < 0xCC0 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [shown, HC.L, HC.P, HC.D, Smb.Bound.SpeedLink.pos16, q32] at *
  bv_decide

/-- `hc_move` with Right held. -/
theorem hc_auto {r : Ram} (spring : r 0x70E = 0) (e5 : r 0x0E = 5) (dry : r 0x74E ≠ 0) (pad : r 0x6FC = 1) :
    ∃ lock, hc (moveRam r) = scC (mvC (hc r) (speed r)) lock 1 := by
  have p := (auto_pads e5 dry pad).2.2
  have k : moveRam r 0x0C = ctrl2Apply (raw (source r)) 0x0C := by
    rw [moveRam_eq]
    unfold scrollApply
    simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
    rfl
  refine ⟨ctrl2Apply (raw (source r)) 0x723, ?_⟩
  rw [← p, k, moveRam_eq, hc_relApply, hc_scroll, hc_ctrl2Apply]
  have e : hc (raw (source r)) = mvC (hc r) (speed r) := by
    show hc (mvConc (xPhysApply (source r))) = _
    rw [hc_mvConc _ (by rw [source_70E]; exact spring), hc_xPhysApply, source_hc]
    rfl
  rw [e]

theorem stopped_on (y : X) (v : UInt8) (h : 1 ≤ y.v) (n : y.v ≤ 0x28) : (stopped y v).md = 1 := by
  obtain ⟨w, f, face, md, xa, rs⟩ := y
  simp only [stopped, bne] at *
  bv_decide

#print axioms auto_sink
#print axioms clear_c
end Smb.Level.Play
