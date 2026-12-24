import Smb.Exec.Play.Timers

/-! Phase accounting for the 21-run interval timer. Each handler has one
timer row, including handlers charged two frames. Pauses and TimerControl
freezes can skip the decrement. Count the decrements to connect phase and
elapsed time in a leg instead of minimizing them independently. -/
namespace Smb.Bound.IntervalPhase
open Smb.Model.Play

def tick (r : Ram) : Nat :=
  if r 0x776 &&& 1 != 0 then 0 else
  if r 0x747 != 0 && r 0x747 - 1 != 0 then 0 else 1

private theorem one_byte (b : UInt8) (small : b ≤ 20) :
    let next := bif (b - 1) &&& 128 != 0 then (20 : UInt8) else b - 1
    next.toNat ≤ 20 ∧ (next.toNat + 1) % 21 = b.toNat := by
  have all : ∀ i : Fin 256, let b := i.val.toUInt8
    b ≤ 20 → (let next := bif (b - 1) &&& 128 != 0 then (20 : UInt8) else b - 1
              next.toNat ≤ 20 ∧ (next.toNat + 1) % 21 = b.toNat) := by native_decide
  have hb := all b.toBitVec.toFin
  simpa using hb (by simpa using small)

set_option maxRecDepth 8192 in
theorem timer_phase (r : Ram) (small : r 0x77F ≤ 20) :
    let next := timersApply r 0x77F
    next.toNat ≤ 20 ∧ (next.toNat + tick r) % 21 = (r 0x77F).toNat := by
  have cap : (r 0x77F).toNat ≤ 20 := small
  have h := one_byte _ small
  have rot (s : Ram) : rotApply s 0x77F = s 0x77F := rfl
  have inc (s : Ram) : inc09 s 0x77F = s 0x77F := rfl
  have dec (s : Ram) (top : UInt8) : tDecN top s 0x77F = s 0x77F := rfl
  cases pause : (r 0x776 &&& 1 != 0) <;>
    cases frozen : (r 0x747 != 0 && r 0x747 - 1 != 0) <;>
    simp only [timersApply, tick, pause, frozen, Bool.cond_false, Bool.cond_true,
      Bool.false_eq_true, ite_true, ite_false, rot, inc, dec]
  · exact h
  all_goals exact ⟨cap, Nat.mod_eq_of_lt (show (r 0x77F).toNat < 21 by omega)⟩

/-- The phase at the end, together with the number of executed timer
decrements, determines the phase at the start. Only the timer byte needs
to be preserved by the remainder of each handler. -/
theorem phase_span (row : Nat → Ram) (n : Nat) (first : row 0 0x77F ≤ 20)
    (carry : ∀ i < n, row (i+1) 0x77F = timersApply (row i) 0x77F) :
    (row n 0x77F).toNat ≤ 20 ∧
    ((row n 0x77F).toNat + ((List.range n).map fun i => tick (row i)).sum) % 21 =
        (row 0 0x77F).toNat := by
  induction n with
  | zero => have small : (row 0 0x77F).toNat ≤ 20 := first
            simp; omega
  | succ n ih =>
    obtain ⟨h0,hprev⟩ := ih (fun i hi => carry i (by omega))
    have hstep := timer_phase (row n) (show row n 0x77F ≤ 20 from h0)
    rw [← carry n (by omega)] at hstep
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    obtain ⟨hn, h⟩ := hstep
    exact ⟨hn, by omega⟩

#print axioms phase_span
end Smb.Bound.IntervalPhase
