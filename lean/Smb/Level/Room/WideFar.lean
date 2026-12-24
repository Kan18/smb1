import Smb.Level.Play.Paced
import Smb.Bound.BonusFaithDPBounds

/-!
# Too far to the left, whatever he touches

`Short rem v p`: with speed `v` at position `p` (1/256 pixel) he does not get to pixel 195 in `rem` frames: his speed goes up by at most 2 a
frame, to 40. It is what the search of the bonus room prunes by, and every `Paced` frame keeps it (`Short.move`), so a state the search
has dropped needs no exact step any more.
-/
namespace Smb.Level.Room
open Smb.Level.Play Smb.Goal.BonusDP Smb.Model.Play
open Smb.Bound.SpeedLink (speedOk)
open Smb.Bound.Opening33 (X stepX stopped forward)
open Smb.Exec.Launch (allowL lrOf)

def Short (rem : Nat) (v : UInt8) (p : Nat) : Prop := p + rampOf v rem < need

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- His routine raises the forward speed by at most 2. -/
theorem stepX_speed (x : X) (st lr ab timer sb coll area : UInt8) (ok : speedOk x.v = true)
    (y : speedOk (stepX x st lr area ab timer 8 sb coll).v = true) :
    (stepX x st lr area ab timer 8 sb coll).v ≥ 0x80 ∨ (stepX x st lr area ab timer 8 sb coll).v ≤ 2 ∨
      (x.v < 0x80 ∧ (stepX x st lr area ab timer 8 sb coll).v ≤ x.v + 2) := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [stepX, xPhysics, animSpeed, imposeFriction, tbl3, speedOk, bne] at *
  bv_decide

theorem allow_eq {v : UInt8} : allowL v ≤ max (pvN v * 16) 256 := by
  rw [allowL_eq]
  unfold forward pvN
  have := v.toNat_lt
  by_cases h : v < 128
  · simp only [h, ↓reduceIte]
    split
    · rw [UInt8.toNat_toUInt16]; omega
    · omega
  · simp only [h, ↓reduceIte, Nat.zero_mul]; simp

private theorem pv_ok {v : UInt8} (h : speedOk v = true) : pvN v ≤ 40 := by
  simp only [speedOk, Bool.or_eq_true, decide_eq_true_eq] at h
  unfold pvN
  split
  · rename_i lt
    have lt := UInt8.lt_iff_toNat_lt.1 lt
    rcases h with h | h
    · exact UInt8.le_iff_toNat_le.1 h
    · have h := UInt8.le_iff_toNat_le.1 h
      simp only [UInt8.reduceToNat] at h lt; omega
  · omega

/-- **A frame keeps him short.** -/
theorem Short.move {rem : Nat} {x x' : X} {p p' : Nat} (ok : speedOk x.v = true) (h : Short (rem + 1) x.v p) (m : Paced x p x' p') :
    Short rem x'.v p' := by
  have o := pv_ok ok
  have step : rampOf x.v (rem + 1) = max (min (pvN x.v + 2) 40 * 16) 256 + rampOf.go (min (pvN x.v + 2) 40) rem := rfl
  unfold Short at *
  rw [step] at h
  have fin (q : p' ≤ p + max (min (pvN x.v + 2) 40 * 16) 256) (w : pvN x'.v ≤ min (pvN x.v + 2) 40) : p' + rampOf x'.v rem < need := by
    have := go_mono rem _ _ w
    have e : rampOf x'.v rem = rampOf.go (pvN x'.v) rem := rfl
    omega
  have zero : pvN 0 = 0 := rfl
  rcases m with ⟨-, hv, hp⟩ | ⟨st, lr, ab, timer, sb, coll, area, y, -, -, -, hy, oy, hv, -, hp⟩
  · refine fin (by omega) ?_
    rcases hv with e | e <;> rw [e] <;> omega
  · have s := stepX_speed x st lr ab timer sb coll area ok (by rw [← hy]; exact oy)
    rw [← hy] at s
    have oy := pv_ok oy
    have w : pvN y.v ≤ min (pvN x.v + 2) 40 := by
      rcases s with s | s | ⟨s1, s2⟩
      · have : pvN y.v = 0 := by unfold pvN; rw [ite_eq_right (by rw [UInt8.not_lt]; exact s)]
        omega
      · have : pvN y.v ≤ 2 := by
          unfold pvN; split
          · exact UInt8.le_iff_toNat_le.1 s
          · omega
        omega
      · have a := UInt8.lt_iff_toNat_lt.1 s1
        have b := UInt8.le_iff_toNat_le.1 s2
        rw [UInt8.toNat_add] at b
        simp only [UInt8.reduceToNat] at a b
        have e : pvN x.v = x.v.toNat := by unfold pvN; rw [ite_eq_left s1]
        have : pvN y.v ≤ y.v.toNat := by unfold pvN; split <;> omega
        omega
    refine fin ?_ ?_
    · have := allow_eq (v := y.v); omega
    · rcases hv with e | e <;> rw [e]
      · exact w
      · omega

#print axioms Short.move
end Smb.Level.Room
