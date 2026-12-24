import Smb.Level.Play.Castle
import Smb.Level.Play.Body

/-!
# The walk to the castle: a frame of the real game off the pole is one of `Stroll`

`stroll_walks`: with `$0E = 5`, Right held (`$6FC = 1`), `$783 = 0` and bit 0 of `$490` set, his routine and the push behind it are the case
`walks` of `Stroll`, with `pace` for the position. Between the frame's start `r` and his routine at `a` only the timers go down, and
behind the push at `d` he may still be stopped, but is not moved.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Model.Play Smb.Exec.Launch
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (X readX stepX stopped raw source)

theorem allow_gain (v : UInt8) : allowL v = gainL true v := by unfold allowL gainL; simp

/-- What his routine reads while Right is held for him: no jump starts. -/
theorem auto_cells (r : Ram) (e5 : r 0x0E = 5) (dry : r 0x74E ≠ 0) (pad : r 0x6FC = 1) :
    source r 0x490 = r 0x490 ∧ source r 0x74E = r 0x74E ∧ source r 0x0E = 5 ∧ source r 0x783 = r 0x783 ∧ source r 0x6FC = 1 ∧
      source r 0x0A = 0 ∧ source r 0x0C = 1 ∧ source r 0x1D = r 0x1D := by
  have e : (r 0x0E == 0x0B) = false := by rw [e5]; decide
  have l : (r 0x74E == 0) = false := beq_eq_false_iff_ne.mpr dry
  have joy : ctrlInJoy r = 1 := by simp [ctrlInJoy, ctrlInClear, l, pad]
  have down : ctrlInDown r = false := by unfold ctrlInDown; rw [joy]; simp only [show (1 : UInt8) &&& 4 = 0 from rfl, bne_self_eq_false, Bool.false_and]
  have a0 : crouchApply (ctrlInApply r) 0x0A = 0 := by
    have h : crouchApply (ctrlInApply r) 0x0A = ctrlInJoy r &&& 0xC0 := by simp (config := { decide := true }) [crouchApply, ctrlInApply, e]
    rw [h, joy]; rfl
  have s : source r = crouchApply (ctrlInApply r) := by
    show jumpApply (crouchApply (ctrlInApply r)) = _
    unfold jumpApply
    have : (jumpInOf (crouchApply (ctrlInApply r))).starts = false := by simp [jumpInOf, JumpIn.starts, a0]
    simp [this]
  rw [s]
  refine ⟨?_, ?_, ?_, ?_, ?_, a0, ?_, ?_⟩ <;> simp (config := { decide := true }) [crouchApply, ctrlInApply, joy, down, e5]

/-- **His routine and the push**, from `a` to `d`. -/
theorem auto_moved {a b c d : Ram} (e5 : a 0x0E = 5) (dry : a 0x74E ≠ 0) (pad : a 0x6FC = 1) (run : a 0x783 = 0)
    (s : Steer a) (world : (hc a).L < 0xFF00) (st : Stepped a b) (bc : colliding.Still b c) (b6 : c 0x6FF = b 0x6FF) (cd : d = c ∨ Push.Pushed c d) :
    Hale d ∧ ∃ y, y = stepX (readX a) (a 0x1D) 1 (a 0x74E) 0 0 5 1 (a 0x490) ∧ (d 0x57 = y.v ∨ d 0x57 = 0) ∧ readX d = stopped y (d 0x57) ∧
      pace d ≤ pace a + gainL true y.v := by
  obtain ⟨g1, g2, g3, g4⟩ := body_moved (by rw [e5]; decide) s world st bc b6 cd
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := auto_cells a e5 dry pad
  have step := Smb.Bound.Opening33.read_raw (source a)
  rw [Stride.source_x, c1, c2, c3, c4, c5, c6, c7, c8, run] at step
  exact ⟨g1, _, step, g4, g3, by rw [← allow_gain]; exact g2⟩

/-- A state between two frames as `Stroll` sees it. -/
def stroller (sure : Nat) (r : Ram) : Stroller := ⟨r 0x1D, readX r, r 0x789, r 0x783, pace r, sure⟩

/-- **A frame off the pole.** -/
theorem stroll_walks {ground sure : Nat} {r a b c d e : Ram} (e5 : a 0x0E = 5) (dry : a 0x74E ≠ 0) (pad : a 0x6FC = 1) (run : a 0x783 = 0)
    (start : a 0x1D = r 0x1D ∧ readX a = readX r ∧ pace a = pace r ∧ a 0x490 = r 0x490)
    (time : Ticked (stroller sure r) (a 0x789) (a 0x783)) (free : r 0x490 &&& 1 = 1)
    (s : Steer a) (world : (hc a).L < 0xFF00) (st : Stepped a b) (bc : colliding.Still b c) (b6 : c 0x6FF = b 0x6FF) (cd : d = c ∨ Push.Pushed c d)
    (rest : readX e = { readX d with v := e 0x57 } ∧ (e 0x57 = d 0x57 ∨ e 0x57 = 0) ∧ pace e = pace d ∧ e 0x783 = a 0x783)
    (off : e 0x1D ≠ 3) (stands : sure ≠ 0 → r 0x1D = 0) : Stroll true ground (stroller sure r) (stroller (sure - 1) e) := by
  obtain ⟨_, y, hy, hv, hx, hp⟩ := auto_moved e5 dry pad run s world st bc b6 cd
  obtain ⟨s1, s2, s3, s4⟩ := start
  obtain ⟨r1, r2, r3, r4⟩ := rest
  have n3 : r 0x1D ≠ 3 := by
    rw [← s1]; rcases s.falls.state with h | h | h <;> rw [h] <;> decide
  refine .walks (c' := stroller (sure - 1) e) (side := a 0x789) (coll := r 0x490) (area := a 0x74E) (y := y) n3 off stands rfl ?_ dry free ?_ ?_ ?_ ?_
  · show Ticked _ _ (e 0x783)
    rw [r4]; exact time
  · show y = stepX (readX r) (r 0x1D) 1 _ 0 (e 0x783) 5 1 _
    rw [r4, run, ← s1, ← s2, ← s4]; exact hy
  · show e 0x57 = y.v ∨ e 0x57 = 0
    rcases r2 with h | h
    · rw [h]; exact hv
    · exact .inr h
  · show readX e = stopped y (e 0x57)
    rw [r1, hx]; rfl
  · show pace e ≤ pace r + _
    rw [r3, ← s3]; exact hp

#print axioms stroll_walks
end Smb.Level.Play
