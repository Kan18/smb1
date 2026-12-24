import Smb.Level.Leg

/-!
# A leg started later

A handler run does not look at the clock, so a leg proved with its own clock, such as one that starts at 0 when play
begins, holds as well when its states are met `d` frames later (`Leg.shift`).
-/
namespace Smb.Level
open Smb.Plan Smb.Hardware

namespace Leg
variable {S : Spec} {T : Nat} {A E : Cls}

/-- The class `A` met `d` frames later. -/
def Cls.later (d : Nat) (A : Cls) : Cls := fun q c => d ≤ q ∧ A (q - d) c

theorem until_shift {d q₀ q : Nat} {c₀ c : Plan.Core} (hd : d ≤ q₀) (p : Until S (Cls.later d E) q₀ c₀ q c) :
    Until S E (q₀ - d) c₀ (q - d) c := by
  induction p with
  | start => exact .start
  | @tick q n c c' p hne ht ih =>
    have := p.le
    have e : q + n - d = q - d + n := by omega
    rw [e]
    refine .tick ih ?_ ht
    rcases hne with h | h
    · exact .inl (by omega)
    · exact .inr fun hh => h ⟨by omega, hh⟩

/-- **A leg `d` frames later.** -/
theorem shift (d : Nat) (h : Leg S T A E) : Leg S (T + d) (Cls.later d A) (Cls.later d E) := by
  intro q₀ c₀ ⟨hd, ha⟩ q c path hq hn
  have := path.le
  refine h (q₀ - d) c₀ ha (q - d) c (until_shift hd path) (by omega) ?_
  rcases hn with e | e
  · exact .inl (by omega)
  · exact .inr fun hh => e ⟨by omega, hh⟩

end Leg

end Smb.Level
