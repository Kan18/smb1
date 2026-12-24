import Smb.Level.Thru

/-!
# The phase of the 21-frame timer

`$77F` counts down once in a handler run that is not paused and not frozen (`$747` is 2 or more), and starts again at `$14` after 0.
So it is a function of the number of runs in which it moved. `Phased N E q r`: at charge `q` that number is some `n` with `N ≤ n`, and
at least `E` of the charges did not move it. The lower bound is what counts, the period is 21. `Phased.bound` is what it says at the end.
-/
namespace Smb.Level
open Smb.Plan Smb.Hardware Smb.Mach

/-- One step of `$77F`. -/
def phaseDown (u : UInt8) : UInt8 := if u = 0 then 0x14 else u - 1

/-- `$77F` after `n` steps from 0, its value behind the clear. -/
def phase : Nat → UInt8
  | 0 => 0
  | n + 1 => phaseDown (phase n)

/-- **What one handler run does to `$77F`**, and why. It moves it; or the game is paused, which the frame counter `$09` shows; or `$747`
is 2 or more. -/
inductive PhaseStep (r r' : Ram) : Prop
  | moved (h : r' 0x77F = phaseDown (r 0x77F))
  | paused (h : r' 0x77F = r 0x77F) (c : r' 0x09 = r 0x09)
  | frozen (h : r' 0x77F = r 0x77F) (c : r' 0x09 = r 0x09 + 1) (two : 2 ≤ r 0x747)

/-- `$77F` has moved in `n ≥ N` runs, and `q` is at least `E` more than that. -/
def Phased (N E q : Nat) (r : Ram) : Prop := ∃ n, N ≤ n ∧ n + E ≤ q ∧ r 0x77F = phase n

theorem phaseDown_le {u : UInt8} (h : u ≤ 0x14) : phaseDown u ≤ 0x14 := by
  unfold phaseDown; split
  · exact UInt8.le_refl _
  · bv_decide

theorem phase_le : ∀ n, phase n ≤ 0x14
  | 0 => by decide
  | n + 1 => phaseDown_le (phase_le n)

theorem phase_period (n : Nat) : phase (n + 21) = phase n := by
  induction n with
  | zero => decide
  | succ n ih => rw [show n + 1 + 21 = (n + 21) + 1 by omega, phase, ih]; rfl

/-- 0, 20, 19, …, 1, 0, 20, … -/
theorem phase_eq (n : Nat) : phase n = if n % 21 = 0 then 0 else (21 - n % 21).toUInt8 := by
  have low : ∀ m, m < 21 → phase m = if m % 21 = 0 then 0 else (21 - m % 21).toUInt8 := by decide
  have go : ∀ k m, phase (m + 21 * k) = phase m := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih => intro m; rw [show m + 21 * (k + 1) = (m + 21 * k) + 21 by omega, phase_period, ih]
  have e : phase n = phase (n % 21) := by
    rw [← go (n / 21) (n % 21)]; congr 1; omega
  rw [e, low _ (Nat.mod_lt _ (by decide)), Nat.mod_mod]

/-- What is left of a period, and what is gone of it. -/
theorem phase_sum (n : Nat) : n + (phase n).toNat = 21 * ((n + 20) / 21) := by
  rw [phase_eq]
  split
  · rw [show (0 : UInt8).toNat = 0 from rfl]; omega
  · rw [show ((21 - n % 21).toUInt8).toNat = 21 - n % 21 by
      show (21 - n % 21) % 256 = _
      omega]
    omega

variable {N E q : Nat} {r r' : Ram}

theorem Phased.start (h : r 0x77F = 0) : Phased 0 q q r := ⟨0, Nat.le_refl _, by omega, h⟩

theorem Phased.small (h : Phased N E q r) : r 0x77F ≤ 0x14 := by
  obtain ⟨n, _, _, e⟩ := h; rw [e]; exact phase_le n

theorem Phased.mono {N' E' q' : Nat} (h : Phased N E q r) (n : N' ≤ N) (e : E' + q ≤ E + q') : Phased N' E' q' r := by
  obtain ⟨m, h1, h2, h3⟩ := h; exact ⟨m, by omega, by omega, h3⟩

/-- **A run that moves it**, of `k + 1` charges. -/
theorem Phased.moved (h : Phased N E q r) (s : r' 0x77F = phaseDown (r 0x77F)) (k : Nat) : Phased (N + 1) (E + k) (q + (k + 1)) r' := by
  obtain ⟨m, h1, h2, h3⟩ := h
  exact ⟨m + 1, by omega, by omega, by rw [s, h3]; rfl⟩

/-- **A run that leaves it**, of `k` charges. -/
theorem Phased.stayed (h : Phased N E q r) (s : r' 0x77F = r 0x77F) (k : Nat) : Phased N (E + k) (q + k) r' := by
  obtain ⟨m, h1, h2, h3⟩ := h
  exact ⟨m, h1, by omega, s.trans h3⟩

/-- **A run of one charge in which the frame counter goes on** counts as a move, unless `$747` is 2 or more. -/
theorem Phased.step (h : Phased N E q r) (s : PhaseStep r r') (free : r 0x747 < 2) (c : r' 0x09 ≠ r 0x09) : Phased (N + 1) E (q + 1) r' := by
  cases s with
  | moved a => exact h.moved a 0
  | paused _ e => exact absurd e c
  | frozen _ _ two => exact absurd two (UInt8.not_le.2 free)

/-- A run that may be paused or frozen. -/
theorem Phased.any (h : Phased N E q r) (s : PhaseStep r r') : Phased (N + 1) E (q + 1) r' ∨ (r' 0x09 = r 0x09 ∨ 2 ≤ r 0x747) ∧ Phased N (E + 1) (q + 1) r' := by
  cases s with
  | moved a => exact .inl (h.moved a 0)
  | paused a e => exact .inr ⟨.inl e, h.stayed a 1⟩
  | frozen a _ two => exact .inr ⟨.inr two, h.stayed a 1⟩

/-- **What the phase says about the charge**: `N` moves take whole periods, but for what `$77F` still shows. -/
theorem Phased.bound (h : Phased N E q r) : E + 21 * ((N + 20) / 21) ≤ q + (r 0x77F).toNat := by
  obtain ⟨m, h1, h2, h3⟩ := h
  have := phase_sum m
  have : (N + 20) / 21 ≤ (m + 20) / 21 := Nat.div_le_div_right (by omega)
  rw [h3]; omega

#print axioms phase_eq
#print axioms Phased.bound
#print axioms Phased.step
end Smb.Level
