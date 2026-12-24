import Smb.Level.Play.IdleCuts

/-!
# A frame in which small Mario is stopped: the cuts

Small Mario gets big at `$D840`, where `$756` is set to 1 and `SetPRout` is called with 9 (`superJ`); so up to there `$756` can be held at 0. Everything else that stops him kills him.
The check is in `IdleSmall`, and what it says in `IdleTicks`.
-/
namespace Smb.Level.Play.Idle
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- He gets big: `$D840` to `$D84C`, with the call of `SetPRout`. The thing he takes is in slot 5 (`$08`), and X is 5 again behind it. -/
def superW : List (UInt16 × UInt16) := [(0x0E, 0x0E), (0x1D, 0x1D), (0x747, 0x747), (0x756, 0x756), (0x775, 0x775), (0x1F4, 0x1F5)]
def superC : Cells := [(0x0E, .set [9]), (0x747, .set [0xFF]), (0x756, .set [1])]
def fifth : Cells := [(0x08, .set [5])]
def superFam : List Family := [⟨superW, [⟨fifth, [superC]⟩]⟩]
theorem super_ok : passing.familiesOk goingHints (.set [5]) 0xD840 0xD84C 0xF5 superFam = true := by native_decide
def superJ : Joint passing :=
  stretchJoint passing super_ok superW fifth [superC] (by native_decide) (by decide) (fun _ => True) fun _ _ _ h =>
    ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, h⟩
theorem super_eff {x y : Ram} (h : Did superFam x y) : y 0x0E = 9 ∧ y 0x747 = 0xFF := by
  obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ := h
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  exact ⟨by simpa [VS.mem] using k (0x0E, .set [9]) (by simp [superC]), by simpa [VS.mem] using k (0x747, .set [0xFF]) (by simp [superC])⟩

/-- Until he is stopped he stays small, and his task may become any but 9 to `$C`. -/
def freshM : Follow := { held := [0x747, 0x756], loose := [(0x0E, .set [0, 1, 2, 3, 4, 5, 6, 7, 8])] }
def sameM : Follow := { held := [0x0E, 0x747, 0x756] }
/-- Up to the timers: `resting`, and he stays small. -/
def restS : Follow := { held := 0x756 :: ruhe, solo := true }
def smallSt : Cells := [(0x0E, .set [8]), early, (0x747, .set [0]), (0x756, .set [0]), hundreds]
theorem small_puts : passing.puts (hitCells [0xB]) = true := by native_decide
/-- Small Mario grows or dies; he is not hurt and takes no flower. -/
def smallJs : List (Joint passing × Follow) :=
  (sortJoint, restS) :: (pauseJoint passing passing_limits, restS) :: (loopJoint, freshM) :: (superJ, sameM) :: (hitJoint passing passing_limits [0xB] small_puts, sameM) :: longJs sameM
theorem small_start : passing.startOk (watched smallSt restS) = true := by native_decide

end Smb.Level.Play.Idle
