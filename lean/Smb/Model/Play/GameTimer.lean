import Smb.Exec.Play.GameTimer
import Smb.Model.Play.Ram

/-!
# `RunGameTimer` (`$B74F`, called at `$AF35`) on the model cells, tick path

When the timer runs (`OperMode` `$770` ≠ 0, `$0E` ≥ 8 and ≠ `$0B`, `$B5` < 2, `GameTimerCtrlTimer` `$787` = 0) and
the clock `$7F8`-`$7FA` is not 000, the routine reloads `$787` := `$18` and calls `DigitsMathRoutine` (`$8F5F`) with
`Y = $23` and the modifier `$139` := `$FF`: one pass of the add loop per digit, from `$7FA` (`X = 5`) up. Each pass
adds the modifier `$134 + X` to the digit; a negative sum becomes 9 and decrements the next modifier, a sum of 10 or
more loses 10 and increments it (`dmDig`). With the next modifiers `$138`, `$137` both 0 before the call (an
invariant clause, `spec_timerInv`), the new digits are `clockTick` of the old ones. Then the status-bar record
(`$8F06`, W6) is written; that is outside the model.

`gameTimerApply` writes exactly the model cells `$787`, `$7F8`, `$7F9`, `$7FA`. It is exact for any digit bytes, not
only decimal ones. The game clock matters for time: the flag tally's length depends on the digits left.
-/
namespace Smb.Model.Play

theorem gameTimerApply_keep (r : Ram) {i : UInt16} (h1 : i ≠ 0x787) (h2 : i ≠ 0x7F8) (h3 : i ≠ 0x7F9)
    (h4 : i ≠ 0x7FA) : gameTimerApply r i = r i := by
  simp [gameTimerApply, h1, h2, h3, h4]

/-- On decimal digits with a nonzero clock, one tick is one unit less (checked on all 999 clocks). -/
theorem clockTick_dec : ((List.range 1000).all fun n =>
    n == 0 || (let t := clockTick (n / 100).toUInt8 (n / 10 % 10).toUInt8 (n % 10).toUInt8
      t.1.toNat * 100 + t.2.1.toNat * 10 + t.2.2.toNat == n - 1)) = true := by native_decide

end Smb.Model.Play
