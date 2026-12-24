import Smb.Exec.Play.Ram

/-!
# `PauseRoutine` (`$8182`)

In game mode (`OperMode` `$770` = 2, or 1 with `OperMode_Task` `$772` = 3):

```
if GamePauseTimer ($777) ≠ 0:      GamePauseTimer -= 1
elif start pressed ($6FC & $10):
  unless GamePauseStatus ($776) bit 7 (start already held):
    GamePauseTimer := $2B; PauseSoundQueue ($FA) := $776 + 1; GamePauseStatus := ($776 ^ 1) | $80
else:                              GamePauseStatus &= $7F
```

Outside game mode it changes nothing.
-/
namespace Smb.Model.Play

def pauseOn (r : Ram) : Bool := r 0x770 == 2 || (r 0x770 == 1 && r 0x772 == 3)

def pauseApply (r : Ram) (i : UInt16) : UInt8 :=
  bif !pauseOn r then r i
  else bif r 0x777 != 0 then (bif i == 0x777 then r 0x777 - 1 else r i)
  else bif r 0x6FC &&& 0x10 == 0 then (bif i == 0x776 then r 0x776 &&& 0x7F else r i)
  else bif r 0x776 &&& 0x80 != 0 then r i
  else bif i == 0x777 then 0x2B else bif i == 0xFA then r 0x776 + 1
  else bif i == 0x776 then (r 0x776 ^^^ 1) ||| 0x80 else r i

end Smb.Model.Play
