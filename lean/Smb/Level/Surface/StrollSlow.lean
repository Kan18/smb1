import Smb.Level.Surface.StrollSink

/-!
# His fall on the walk to the castle, move by move

`auto_slow`: `auto_sink`, and in one movement his speed downwards grows by 1 at most.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Model.Play
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.SpeedPlay
open Smb.Bound.Opening33 (X readX stepX stopped raw source)

theorem gentle_slow (v f d : UInt8) (h : gentle v f d = true) :
    (Smb.Routine.gravityVel 0 d 0 4 ((v.toUInt16 <<< 8) ||| f.toUInt16) >>> 8).toUInt8 ≤ v + 1 := by
  simp only [gentle, Smb.Routine.gravityVel] at *
  bv_decide

theorem gentle_less {v : UInt8} (h : v ≤ 4) : v ≤ v + 1 := by bv_decide

theorem air_slow {r : Ram} (n : r 0x0E ≠ 0x0B) (one : r 0xB5 = 1) (low : r 0xCE ≤ 0xF0) (s : gentle (r 0x9F) (r 0x433) (r 0x70A) = true) (hd : r 0x709 = r 0x70A) :
    let e := airApply r
    e 0xB5 = 1 ∧ (e 0xCE = r 0xCE + r 0x9F ∨ e 0xCE = r 0xCE + r 0x9F + 1) ∧ gentle (e 0x9F) (e 0x433) (e 0x70A) = true ∧ e 0x1D = r 0x1D ∧ e 0x9F ≤ r 0x9F + 1 := by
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
  have sl := gentle_slow _ _ _ s
  simp only at by_ nx sl ⊢
  rw [e, g 0x70A (by decide), g 0x1D (by decide)]
  have pB : gravApply r2 0xB5 = ((((((r2 0xB5).toUInt32 <<< 16) ||| ((r2 0xCE).toUInt32 <<< 8) ||| (r2 0x416).toUInt32) + Smb.Routine.sext16 (((r2 0x9F).toUInt16 <<< 8) ||| (r2 0x433).toUInt16)) &&& 0xFFFFFF) >>> 16).toUInt8 := rfl
  have pC : gravApply r2 0xCE = ((((((r2 0xB5).toUInt32 <<< 16) ||| ((r2 0xCE).toUInt32 <<< 8) ||| (r2 0x416).toUInt32) + Smb.Routine.sext16 (((r2 0x9F).toUInt16 <<< 8) ||| (r2 0x433).toUInt16)) &&& 0xFFFFFF) >>> 8).toUInt8 := rfl
  have a : gravApply r2 0x9F = (Smb.Routine.gravityVel 0 (r2 0x709) 0 4 (((r2 0x9F).toUInt16 <<< 8) ||| (r2 0x433).toUInt16) >>> 8).toUInt8 := rfl
  have b : gravApply r2 0x433 = (Smb.Routine.gravityVel 0 (r2 0x709) 0 4 (((r2 0x9F).toUInt16 <<< 8) ||| (r2 0x433).toUInt16)).toUInt8 := rfl
  rw [pB, pC, a, b, k1, k2, k3, k4, k5, k7, one, hd]
  exact ⟨by_.1, by_.2, nx, rfl, sl⟩

theorem auto_slow {r : Ram} (e5 : r 0x0E = 5) (dry : r 0x74E ≠ 0) (pad : r 0x6FC = 1) (one : r 0xB5 = 1) (low : r 0xCE ≤ 0xF0)
    (s : gentle (r 0x9F) (r 0x433) (r 0x70A) = true) (st : r 0x1D = 0 ∨ r 0x1D = 2) :
    let e := moveRam r
    e 0xB5 = 1 ∧ gentle (e 0x9F) (e 0x433) (e 0x70A) = true ∧ e 0x1D = r 0x1D ∧
      ((r 0x1D = 0 ∧ e 0xCE = r 0xCE ∧ e 0x9F = r 0x9F) ∨ e 0xCE = r 0xCE + r 0x9F ∨ e 0xCE = r 0xCE + r 0x9F + 1) ∧ e 0x9F ≤ r 0x9F + 1 := by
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
      ((_ ∧ onGroundApply q 0xCE = _ ∧ onGroundApply q 0x9F = _) ∨ _) ∧ onGroundApply q 0x9F ≤ _
    rw [k (i := 0xB5) (by decide), k (i := 0x9F) (by decide), k (i := 0x433) (by decide), k (i := 0x70A) (by decide), k (i := 0x1D) (by decide), k (i := 0xCE) (by decide)]
    exact ⟨one, s, rfl, .inl ⟨z, rfl, rfl⟩, gentle_less (gentle_rest s).2⟩
  · rw [ite_eq_right (by rw [z]; decide), ite_eq_right (by rw [z]; decide)]
    let q' := Ram.set q 0x709 (q 0x70A)
    have k {i : UInt16} (h : i ∈ droopCells) : q' i = r i := (Ram.set_ne _ _ (by revert h; revert i; decide)).trans (hq h)
    have k9 : q' 0x709 = q' 0x70A := (Ram.set_same _ _ _).trans (Ram.set_ne _ _ (by decide)).symm
    have kE : q' 0x0E ≠ 0x0B := by
      have : q' 0x0E = source r 0x0E := (Ram.set_ne _ _ (by decide)).trans ((Ram.set_ne _ _ (by decide)).trans (phys_frame _ _ (by decide)))
      rw [this, c3]; decide
    have a := air_slow kE ((k (by decide)).trans one) (by rw [k (by decide)]; exact low) (by rw [k (by decide), k (by decide), k (by decide)]; exact s) k9
    simp only at a
    rw [k (i := 0xCE) (by decide), k (i := 0x9F) (by decide), k (i := 0x1D) (by decide)] at a
    change airApply q' 0xB5 = 1 ∧ gentle (airApply q' 0x9F) (airApply q' 0x433) (airApply q' 0x70A) = true ∧ airApply q' 0x1D = _ ∧ (_ ∨ airApply q' 0xCE = _ ∨ airApply q' 0xCE = _) ∧ airApply q' 0x9F ≤ _
    exact ⟨a.1, a.2.2.1, a.2.2.2.1, .inr a.2.1, a.2.2.2.2⟩

/-- On the ground his height and his speed downwards stay. -/
theorem auto_ground {r : Ram} (e5 : r 0x0E = 5) (dry : r 0x74E ≠ 0) (pad : r 0x6FC = 1) (z : r 0x1D = 0) : moveRam r 0xCE = r 0xCE ∧ moveRam r 0x9F = r 0x9F := by
  have so := auto_source r e5 dry pad
  let q := Ram.set (xPhysApply (source r)) 0x789 0x18
  have hq {i : UInt16} (h : i ∈ droopCells) : q i = r i := by
    have c : ∀ i ∈ droopCells, i ≠ 0x789 ∧ i ∉ ([0x450, 0x456, 0x702, 0x701, 0x783] : List UInt16) := by decide
    exact (Ram.set_ne _ _ (c i h).1).trans ((phys_frame _ _ (c i h).2).trans (so i h))
  have h1D : xPhysApply (source r) 0x1D = r 0x1D := (phys_frame _ _ (by decide)).trans (so _ (by decide))
  rw [move_sink r 0xCE (by decide), move_sink r 0x9F (by decide)]
  unfold mvConc
  rw [h1D, ite_eq_left z]
  have k {i : UInt16} (h : i ∈ droopCells) : onGroundApply q i = r i :=
    (onGroundApply_keep _ _ (by revert h; revert i; decide)).trans (hq h)
  exact ⟨k (by decide), k (by decide)⟩

#print axioms auto_slow
end Smb.Level.Play
