import Smb.Exec.Play.Ram

/-!
# The handler's timers (`$80F0`–`$8138`)

```
unless paused (GamePauseStatus $776 bit 0):
  if TimerControl ($747) ≠ 0: TimerControl -= 1; if still ≠ 0: skip the timers
  else (TimerControl = 0 now):
    IntervalTimerControl ($77F) -= 1; if it went negative: $77F := $14, decrement $780..$7A3, else $780..$794
    (each timer that is not 0 goes down by 1)
  FrameCounter ($09) += 1
always: rotate the 7 random bytes $7A7..$7AD right, bit 7 of $7A7 := bit 1 of ($7A7 ^ $7A8); $00 := $7A7 & 2
```
-/
namespace Smb.Model.Play

/-- One pass of the timer loop at `X = x`: the timer `$780 + x` (in the RAM mirror) goes down by 1 unless it is 0. -/
def tDec1 (x : UInt8) (r : Ram) (i : UInt16) : UInt8 :=
  bif i == (0x780 + x.toUInt16 &&& 0x7FF) && r (0x780 + x.toUInt16 &&& 0x7FF) != 0 then
    r (0x780 + x.toUInt16 &&& 0x7FF) - 1 else r i

/-- The timer loop from `X = x` down: every timer `$780`..`$780 + x` that is not 0 goes down by 1. -/
def tDecN (x : UInt8) (r : Ram) (i : UInt16) : UInt8 :=
  bif 0x780 ≤ i && i ≤ 0x780 + x.toUInt16 && r i != 0 then r i - 1 else r i

/-- `inc FrameCounter`. -/
def inc09 (r : Ram) (i : UInt16) : UInt8 := bif i == 0x09 then r 0x09 + 1 else r i

/-- The random-byte rotation (and `$00`). -/
def rotApply (r : Ram) (i : UInt16) : UInt8 :=
  bif i == 0x7A7 then (bif (r 0x7A7 ^^^ r 0x7A8) &&& 2 != 0 then (0x80 : UInt8) else 0) ||| r 0x7A7 >>> 1
  else bif i == 0x7A8 then r 0x7A7 <<< 7 ||| r 0x7A8 >>> 1
  else bif i == 0x7A9 then r 0x7A8 <<< 7 ||| r 0x7A9 >>> 1
  else bif i == 0x7AA then r 0x7A9 <<< 7 ||| r 0x7AA >>> 1
  else bif i == 0x7AB then r 0x7AA <<< 7 ||| r 0x7AB >>> 1
  else bif i == 0x7AC then r 0x7AB <<< 7 ||| r 0x7AC >>> 1
  else bif i == 0x7AD then r 0x7AC <<< 7 ||| r 0x7AD >>> 1
  else bif i == 0x00 then r 0x7A7 &&& 2
  else r i

/-- `TimerControl` and `IntervalTimerControl` when the timers run. -/
def tCtrl (r : Ram) (i : UInt16) : UInt8 :=
  bif i == 0x747 then 0
  else bif i == 0x77F then (bif (r 0x77F - 1) &&& 0x80 != 0 then 0x14 else r 0x77F - 1)
  else r i

/-- The last timer the loop reaches. -/
def tTop (r : Ram) : UInt8 := bif (r 0x77F - 1) &&& 0x80 != 0 then 0x23 else 0x14

def timersApply (r : Ram) (i : UInt16) : UInt8 :=
  bif r 0x776 &&& 1 != 0 then rotApply r i
  else bif r 0x747 != 0 && r 0x747 - 1 != 0 then
    rotApply (inc09 (fun i => bif i == 0x747 then r 0x747 - 1 else r i)) i
  else rotApply (inc09 (tDecN (tTop r) (tCtrl r))) i

end Smb.Model.Play
