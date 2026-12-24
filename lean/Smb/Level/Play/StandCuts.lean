import Smb.Level.Play.IdleCuts

/-!
# Frames in which an interrupted Mario is not moved: the cuts

While he grows (`$0E` = 9), takes a flower (`$C`), or is hurt (`$A`) with `$747` still at `$F0` or more behind its count, his routine is not run. `standing` are the cells that
such a frame leaves alone, whatever the enemies do. `PlayerEnemyCollision` wants `$0E` = 8, and the platforms, springs and hammers want `$747` = 0.

What is not in the list is written: his place on the screen and his sprite (`$3AD`, `$3B8`, `$3C4`, `$755`), the picture's counters (`$70B`, `$70D`, `$711`, `$781`), the pad's copies (`$0C`, `$0D`), and his
size `$754`, but only by `InitChangeSize`: when `$747` gets to `$F8` in the task 9 or to `$F0` in the task `$A`. So there are four checks: `StandGrow`, `StandFlower`, `StandHurt`, and `StandSize` for those two moments.
All are in the area `passing`, so nothing is about one level. What they say is in `Stand`.
-/
namespace Smb.Level.Play.Idle
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- **What stays**: place, height, speeds, forces, state, directions; his box; the screen's place and its lock; `$714` (crouching), `$756` and the timers that count him down. -/
def standing : List UInt16 := [0xB5, 0x57, 0x705, 0x33, 0x45, 0x700, 0x703, 0x6D, 0x86, 0x400, 0x1D, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x490,
  0x0A, 0x0B, 0x3A1, 0x450, 0x456, 0x499, 0x4AC, 0x4AD, 0x4AE, 0x4AF, 0x6FF, 0x701, 0x702, 0x704, 0x706, 0x707, 0x708, 0x70C, 0x70E, 0x70F, 0x710,
  0x713, 0x714, 0x716, 0x719, 0x71A, 0x71B, 0x71C, 0x71D, 0x722, 0x723, 0x74E, 0x756, 0x757, 0x759, 0x770, 0x775, 0x6DE, 0x79F, 0x782, 0x783, 0x784, 0x785, 0x786, 0x789, 0x791]

/-- Up to the count: a paused frame does nothing more. -/
def restC : Follow := { held := 0x754 :: standing ++ ruhe, solo := true }
/-- Behind the count, with his size held. -/
def standM : Follow := { held := 0x0E :: 0x747 :: 0x754 :: standing }
/-- The same where his size changes. -/
def sizeM : Follow := { held := 0x0E :: 0x747 :: standing, loose := [(0x754, .set [0, 1])] }
def standJs (m : Follow) : List (Joint passing × Follow) :=
  [(sortJoint, restC), (pauseJoint passing passing_limits, restC), (ticking, m)] ++ longJs m
def sizeHints : String := goingHints ++ "\ntrack 754\n"

def growS : Cells := [(0x0E, .set [9, 0xC]), early, (0x747, .set ((bytesFrom 0xC6 58).filter (· != 0xF9))), hundreds]
def flowerS : Cells := [(0x0E, .set [0xC]), early, (0x747, .set [0xC2, 0xC3, 0xC4, 0xC5, 0xF9]), hundreds]
def hurtS : Cells := [(0x0E, .set [0xA]), early, (0x747, .set (bytesFrom 0xF2 14)), hundreds]
/-- With more than the two moments: 9 with `$F9` and `$A` with `$F1`. -/
def sizeS : Cells := [(0x0E, .set [9, 0xA]), early, (0x747, .set [0xF1, 0xF9]), hundreds]
theorem growS_start : passing.startOk (watched growS restC) = true := by native_decide
theorem flowerS_start : passing.startOk (watched flowerS restC) = true := by native_decide
theorem hurtS_start : passing.startOk (watched hurtS restC) = true := by native_decide
theorem sizeS_start : passing.startOk (watched sizeS restC) = true := by native_decide

end Smb.Level.Play.Idle
