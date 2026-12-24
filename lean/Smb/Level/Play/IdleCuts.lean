import Smb.Level.Play.EndingTicks

/-!
# Frames of an interrupted Mario: the cuts

He grows (`$0E` = 9), is hurt (`$A`), dies (`$B`) or takes a flower (`$C`). `DonePlayerTask` (`$B273`) ends the interruption: it sets `$747` to 0 and `$0E` to 8. It is called from the
routines 9 and `$C` (stack level `$F5`) and jumped to from routine `$A` (level `$F7`), so there are two cuts, `doneJ`. The cuts of small Mario are in `IdleSmallCuts`. The checks are in `IdleGrow`, `IdleHurt`, `IdleStay`, `IdleDying` and `IdleSmall`, all in the
area `passing`, so nothing here is about one level; what they say is in `IdleTicks`.
-/
namespace Smb.Level.Play.Idle
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def doneW : List (UInt16 × UInt16) := [(0x747, 0x747), (0x0E, 0x0E)]
def doneC : Cells := [(0x747, .set [0]), (0x0E, .set [8])]
def doneFam : List Family := [⟨doneW, [⟨[], [doneC]⟩]⟩]
theorem done_ok5 : passing.familiesOk goingHints .top 0xB273 0xB27C 0xF5 doneFam = true := by native_decide
theorem done_ok7 : passing.familiesOk goingHints .top 0xB273 0xB27C 0xF7 doneFam = true := by native_decide
/-- `DonePlayerTask`. -/
def doneJ {s : UInt8} (h : passing.familiesOk goingHints .top 0xB273 0xB27C s doneFam = true) : Joint passing :=
  stretchJoint passing h doneW [] [doneC] (by native_decide) (by decide) (fun _ => True) fun _ _ _ _ =>
    ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, fun _ h => absurd h List.not_mem_nil⟩

theorem done_eff {x y : Ram} (h : Did doneFam x y) : y 0x747 = 0 ∧ y 0x0E = 8 := by
  obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ := h
  obtain rfl := List.mem_singleton.1 hF
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl := List.mem_singleton.1 hl
  exact ⟨by simpa [VS.mem] using k (0x747, .set [0]) (by simp [doneC]), by simpa [VS.mem] using k (0x0E, .set [8]) (by simp [doneC])⟩

/-- The game timer's cuts. -/
def timeJs (m : Follow) : List (Joint passing × Follow) :=
  [(forkJoint passing passing_limits 0xB764 clockAlts clock_cover, m),
   (forkJoint passing passing_limits 0xB769 digitAlts (fun r m => digit_cover r (passing_mem.1 m)), m), (upJoint.rooted 0xF7, m),
   (runJoint.rooted 0xF7, m), (markJointAt passing passing_limits 0xAF38, m)]
/-- The same where the timer is known to be 100 or more: the test for three zeros is not taken apart, and the time is never up. -/
def longJs (m : Follow) : List (Joint passing × Follow) :=
  [(forkJoint passing passing_limits 0xB764 clockAlts clock_cover, m), (runJoint.rooted 0xF7, m), (markJointAt passing passing_limits 0xAF38, m)]
/-- `timeJs`, with an enemy or a power-up in front, and with the time up. -/
def strikeJs (m : Follow) : List (Joint passing × Follow) :=
  (hitHere, m) :: ((timeJs m).take 2 ++ (hitHere, m) :: (timeJs m).drop 2)

/-- What comes first: the sprites are shuffled, the pause test, the timers. The part before the pause test leaves all of `resting` alone, and a paused frame does nothing more. `m` is the mode behind
the test; a frame that only counts `$747` down passes neither of the last two cuts. -/
def frontJs (m : Follow) (js : List (Joint passing × Follow)) : List (Joint passing × Follow) :=
  (sortJoint, resting) :: (pauseJoint passing passing_limits, m) :: (phaseJointIn passing phase_table, m) :: (incJoint passing passing_limits passing_tocks, m) :: js

def early : UInt16 × VS := (0x746, .set [0])
def hundreds : UInt16 × VS := (0x7F8, .set [1, 2, 3, 4, 5, 6, 7, 8, 9])

/-! ## The end of the interruption -/

/-- Every task but 8. -/
def notEight : VS := .set [0, 1, 2, 3, 4, 5, 6, 7, 9, 0xA, 0xB, 0xC]
/-- Up to `DonePlayerTask` (`v` are the tasks that may be set but by the cuts), and behind it. -/
def asleep (v : VS) : Follow := { held := [], loose := [(0x0E, v)] }
def woken (v : VS) : Follow := { held := [0x747], loose := [(0x0E, v)] }
def growSt : Cells := [(0x0E, .set [9, 0xC]), early]
def hurtSt : Cells := [(0x0E, .set [0xA]), early]
def growJs : List (Joint passing × Follow) := frontJs (asleep (.set hits)) ((doneJ done_ok5, woken (.set hits)) :: strikeJs (woken (.set hits)))
def hurtJs : List (Joint passing × Follow) := frontJs (asleep notEight) ((doneJ done_ok7, woken notEight) :: strikeJs (woken notEight))
theorem grow_start : passing.startOk (watched growSt resting) = true := by native_decide
theorem hurt_start : passing.startOk (watched hurtSt resting) = true := by native_decide

/-! ## In the middle of it -/

/-- He stands still while he grows or takes a flower; `$747` is `$C9` or more. -/
def staySt : Cells := [(0x0E, .set [9, 0xC]), early, (0x747, .set (bytesFrom 0xC9 55)), hundreds]
def stayJs : List (Joint passing × Follow) := [(sortJoint, resting), (pauseJoint passing passing_limits, resting), (ticking, haltWatch)] ++ longJs haltWatch
def dyingM : Follow := { held := [], loose := [(0x0E, .set [6, 0xB])] }
def dyingSt : Cells := [(0x0E, .set [0xB]), early]
def dyingJs : List (Joint passing × Follow) := frontJs dyingM (timeJs dyingM)
theorem stay_start : passing.startOk (watched staySt resting) = true := by native_decide
theorem dying_start : passing.startOk (watched dyingSt resting) = true := by native_decide

end Smb.Level.Play.Idle
