import Smb.Level.Play.LaunchLeft
import Smb.Level.Play.Launch

/-!
# Left and right in the launch: the screen does not move

In the first 31 frames of play Mario is between pixel 1 and pixel 80 of the level, and the screen's left edge is the
level's. So his routine does not scroll, holds him at no edge, and his position is a sum of his speeds.
-/
namespace Smb.Level.Play
open Smb.Model.Play Smb.Sim Smb.Level.Fall Smb.Level.Stride Smb.Exec.Launch
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.SpeedPlay (mvC scC)
open Smb.Bound.Opening33 (X readX stopped forward source raw stepX)

/-- The screen is at the start of the level, and he is not far from its left edge. -/
def flat (a : HC) : Bool :=
  a.pg == 0 && a.lp == 0 && a.lx == 0 && a.rp == 0 && a.rx == 0xFF && a.plat == 0 && a.p755 < 0x50

def spot (a : HC) : UInt32 := a.px.toUInt32 * 256 + a.sub.toUInt32
def shift (v : UInt8) : UInt32 := (if v < 0x80 then v.toUInt32 else v.toUInt32 ||| 0xFFFFFF00) * 16

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem flat_c (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (f : flat a = true) (h1 : 0x100 ≤ spot a + shift v)
    (h2 : spot a + shift v < 0x5000) :
    let b := scC (mvC a v) lock lr
    b.spd = v ∧ flat b = true ∧ spot b = spot a + shift v := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [flat, spot, shift, speedOk, Bool.and_eq_true, beq_iff_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, HC.P, HC.L, HC.R, Smb.Bound.SpeedLink.pos16]
  bv_decide

/-- His position in 1/256 pixels. -/
def posn (r : Ram) : Nat := (r 0x86).toNat * 256 + (r 0x400).toNat

def rightOf (v : UInt8) : Nat := if v.toNat < 128 then v.toNat * 16 else 0

theorem rightOf_le (v : UInt8) : rightOf v ≤ allowL v := by
  unfold rightOf allowL forwardL
  simp only [UInt8.lt_iff_toNat_lt]
  split <;> simp_all <;> split <;> omega

theorem posn_spot (r : Ram) : (spot (hc r)).toNat = posn r := by
  have h1 := (r 0x86).toNat_lt; have h2 := (r 0x400).toNat_lt
  show ((r 0x86).toUInt32 * 256 + (r 0x400).toUInt32).toNat = (r 0x86).toNat * 256 + (r 0x400).toNat
  simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32]
  simp; omega

theorem posn_shift (r : Ram) (v : UInt8) (h : leftOf v ≤ posn r) :
    (spot (hc r) + shift v).toNat = posn r + rightOf v - leftOf v := by
  have h1 := (r 0x86).toNat_lt; have h2 := (r 0x400).toNat_lt; have h3 := v.toNat_lt
  have hp : posn r < 65536 := by unfold posn; omega
  rw [UInt32.toNat_add, posn_spot]
  unfold shift rightOf leftOf at *
  by_cases hv : v.toNat < 128
  · have hv' : v < 0x80 := UInt8.lt_iff_toNat_lt.2 hv
    rw [ite_eq_left hv', ite_eq_left hv, ite_eq_right (by omega : ¬ 128 ≤ v.toNat), UInt32.toNat_mul]
    simp; omega
  · have hv' : ¬ v < 0x80 := fun h => hv (UInt8.lt_iff_toNat_lt.1 h)
    rw [ite_eq_left (by omega : 128 ≤ v.toNat)] at h
    rw [ite_eq_right hv', ite_eq_right hv, ite_eq_left (by omega : 128 ≤ v.toNat)]
    have e : (v.toUInt32 ||| 0xFFFFFF00) = v.toUInt32 + 0xFFFFFF00 := by
      clear h h1 h2 h3 hp hv hv'; bv_decide
    rw [e, UInt32.toNat_mul, UInt32.toNat_add]
    simp; omega

theorem pace_c (a : HC) (f : flat a = true) (h : 0x100 ≤ spot a) : q32 a = spot a := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [flat, spot, q32, HC.D, HC.P, HC.L, Smb.Bound.SpeedLink.pos16, Bool.and_eq_true, beq_iff_eq] at *
  bv_decide

/-- On the screen's first page `pace` is his position. -/
theorem pace_posn {r : Ram} (f : flat (hc r) = true) (h : 256 ≤ posn r) : pace r = posn r := by
  unfold pace
  rw [pace_c _ f (by rw [UInt32.le_iff_toNat_le, posn_spot]; exact h), posn_spot]

/-- What the routine does to him and to the screen, when his speed takes him to a place on the first page. -/
theorem flat_move {r : Ram} (d : Dry r) (ok : speedOk (r 0x57) = true) (f : flat (hc r) = true)
    (h1 : 256 + leftOf (speed r) ≤ posn r + rightOf (speed r)) (h2 : posn r + rightOf (speed r) - leftOf (speed r) < 20480)
    (h3 : leftOf (speed r) ≤ posn r) :
    moveRam r 0x57 = speed r ∧ flat (hc (moveRam r)) = true ∧ posn (moveRam r) = posn r + rightOf (speed r) - leftOf (speed r) := by
  obtain ⟨lock, lr, e⟩ := hc_move d.spring
  have k := posn_shift r (speed r) h3
  have c := flat_c (hc r) (speed r) lock lr (speed_ok ok) f (by rw [UInt32.le_iff_toNat_le, k]; show 256 ≤ _; omega)
    (by rw [UInt32.lt_iff_toNat_lt, k]; exact h2)
  simp only at c
  rw [← e] at c
  exact ⟨c.1, c.2.1, by rw [← posn_spot, c.2.2, k]⟩

/-! ## The other cells of the screen -/

theorem still_screen {r : Ram} (d : Dry r) (p : r 0x755 < 0x50) : Smb.Routine.scrolls (ctrl2Apply (raw (source r))) = false := by
  have hq : hc (ctrl2Apply (raw (source r))) = mvC (hc r) (speed r) := by
    rw [Smb.Bound.SpeedPlay.hc_ctrl2Apply]
    show hc (Smb.Bound.SpeedPlay.mvConc (xPhysApply (source r))) = _
    rw [Smb.Bound.SpeedPlay.hc_mvConc _ (by rw [source_70E]; exact d.spring), Smb.Bound.SpeedPlay.hc_xPhysApply, source_hc]
    rfl
  have e : ctrl2Apply (raw (source r)) 0x755 = r 0x755 := congrArg HC.p755 hq
  unfold Smb.Routine.scrolls
  rw [e]
  have : decide (r 0x755 ≥ 0x50) = false := decide_eq_false (by simpa using p)
  rw [this]; simp

set_option maxRecDepth 10000 in
theorem flat_screen {r : Ram} (d : Dry r) (p : r 0x755 < 0x50) (small : r 0x754 ≠ 0) :
    moveRam r 0x73D = r 0x73D ∧ moveRam r 0x73F = r 0x73F ∧ moveRam r 0x714 = 0 ∧ moveRam r 0x3AD = moveRam r 0x86 - moveRam r 0x71C := by
  have no := still_screen d p
  have k (i : UInt16) (h : i ∈ ([0x73D, 0x73F] : List UInt16)) : raw (source r) i = r i := by
    rw [← step_raw, step_keep r i (by revert i; decide) (by revert i; decide) (by revert i; decide) (by revert i; decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp (config := { decide := true }) [ctrlInApply]
  have c : raw (source r) 0x714 = 0 := by
    have s0 : xPhysApply (source r) 0x714 = 0 := by
      rw [phys_frame _ _ (by decide)]
      show jumpApply _ 0x714 = 0
      rw [jump_frame _ _ (by decide)]
      have : ctrlInApply r 0x754 = r 0x754 := by simp (config := { decide := true }) [ctrlInApply]
      simp [crouchApply, this, small]
    rw [← step_raw]
    change stepRam (xPhysApply (source r)) 0x714 = 0
    rw [← s0]
    unfold stepRam
    have e : Ram.set (xPhysApply (source r)) 0x789 0x18 0x714 = xPhysApply (source r) 0x714 := Ram.set_ne _ _ (by decide)
    generalize Ram.set (xPhysApply (source r)) 0x789 0x18 = q at e
    rw [← e]
    cases xPhysApply (source r) 0x1D == 0 <;> cases xPhysApply (source r) 0x1D == 1 <;> simp only [Bool.cond_true, Bool.cond_false]
    · exact falling_keep _ _ (by decide)
    · exact jumpSwim_keep _ _ (by decide)
    · exact onGroundApply_keep _ _ (by decide)
    · exact onGroundApply_keep _ _ (by decide)
  have kd := k 0x73D (by decide)
  have kf := k 0x73F (by decide)
  rw [moveRam_eq]
  generalize raw (source r) = q at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← kd]
    rw [show q 0x73D = ctrl2Apply q 0x73D from rfl]
    generalize ctrl2Apply q = z at no
    unfold scrollApply
    simp (config := { decide := true }) only [relApply, Smb.Routine.scrollRam, Smb.Routine.gxoRam, Smb.Routine.scrMid]
    rw [no]; simp (config := { decide := true })
  · rw [← kf]
    rw [show q 0x73F = ctrl2Apply q 0x73F from rfl]
    generalize ctrl2Apply q = z at no
    unfold scrollApply
    simp (config := { decide := true }) only [relApply, Smb.Routine.scrollRam, Smb.Routine.gxoRam, Smb.Routine.scrMid]
    rw [no]; simp (config := { decide := true })
  · rw [← c]
    unfold scrollApply
    simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
    rfl
  · generalize scrollApply (ctrl2Apply q) = z
    simp (config := { decide := true }) [relApply]

end Smb.Level.Play
