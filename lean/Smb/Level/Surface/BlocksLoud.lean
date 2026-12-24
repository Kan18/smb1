import Smb.Level.Play.BounceTurns
import Smb.Level.Surface.ScoreCount

/-!
# A loud frame pays from the count

`loud_paid`: with the count of `ScoreCount` and no number in the sixth slot, a frame that is `Loud` for the struck blocks has added points of one of the two goombas (`paid`), or his colours have changed (`$747` = `$FF`).
-/
namespace Smb.Level.Surface.Blocks
open Smb.Level Smb.Level.Play Smb.Level.Play.Bounce Smb.Level.Surface.Score

variable {r r' : Ram} {w : Nat}

theorem loud_paid (h : Count w r) (six : r (Score.numT 5) = 0) (l : Loud r r') : 1 ≤ paid r r' ∨ r' 0x747 = 0xFF := by
  refine l.imp (fun ⟨k, a, n⟩ => ?_) id
  obtain ⟨_, _, _, s⟩ := h
  have no {j : Foe} (z : r (Score.numT j) = 0) (e : j = k) : False := by
    subst e
    have a : r (Score.numT j) = 0x2B := a
    rw [z] at a; cases a
  have one (j : Foe) (e : j = k) : rung (r (Score.numT j)).toNat (r' (Score.numT j)).toNat = 1 := by
    subst e
    have a : r (Score.numT j) = 0x2B := a
    have n : (r' (Score.numT j)).toNat ≠ 0x2B := fun x => n (UInt8.toNat_inj.1 x)
    unfold rung
    rw [a]; exact ite_eq_left ⟨rfl, n⟩
  have all : ∀ k : Foe, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
  unfold paid
  rcases all k with e | e | e | e | e | e
  · rw [one 0 e.symm]; omega
  · rw [one 1 e.symm]; omega
  · exact (no (s.others.none 2 (by decide)) e.symm).elim
  · exact (no (s.others.none 3 (by decide)) e.symm).elim
  · exact (no (s.others.none 4 (by decide)) e.symm).elim
  · exact (no six e.symm).elim

#print axioms loud_paid
end Smb.Level.Surface.Blocks
