import Smb.Exec.Play.Ram

/-!
# `PlayerCtrlRoutine`'s glue between its calls

`ctrl2Apply` (`$B12E`–`$B14B`, after `PlayerMovementSubs`): the bounding-box control
`Player_BoundBoxCtrl` (`$499`) := 1 if Mario is small (`PlayerSize` `$754` ≠ 0), else 2 if crouching
(`CrouchingFlag` `$714` ≠ 0), else 0; and, if `Player_X_Speed` (`$57`) ≠ 0, `Player_MovingDir` (`$45`) :=
1 (right) for a positive speed, 2 (left) for a negative one.
-/
namespace Smb.Model.Play

/-- `PlayerCtrlRoutine`'s start (`$B0E9`–`$B12A`). Unless dying (`GameEngineSubroutine` `$0E` = `$0B`): in a
water area (`AreaType` `$74E` = 0) the joypad byte `$6FC` is cleared unless Mario is on screen
(`Player_Y_HighPos` `$B5` = 1) above `$D0`; then `A_B_Buttons` `$0A` := `$6FC & $C0`, `Left_Right_Buttons`
`$0C` := `& 3`, `Up_Down_Buttons` `$0B` := `& $0C`; down held on the ground (`Player_State` `$1D` = 0) with
left or right held clears both `$0C` and `$0B`. -/
def ctrlInClear (ram : Ram) : Bool := ram 0x74E == 0 && !(ram 0xB5 == 1 && ram 0xCE < 0xD0)

def ctrlInJoy (ram : Ram) : UInt8 := bif ctrlInClear ram then 0 else ram 0x6FC

def ctrlInDown (ram : Ram) : Bool :=
  ctrlInJoy ram &&& 4 != 0 && ram 0x1D == 0 && ctrlInJoy ram &&& 3 != 0

def ctrlInApply (ram : Ram) (i : UInt16) : UInt8 :=
  bif ram 0x0E == 0x0B then ram i
  else bif i == 0x6FC then ctrlInJoy ram
  else bif i == 0x0A then ctrlInJoy ram &&& 0xC0
  else bif i == 0x0C then (bif ctrlInDown ram then 0 else ctrlInJoy ram &&& 3)
  else bif i == 0x0B then (bif ctrlInDown ram then 0 else ctrlInJoy ram &&& 0x0C)
  else ram i

def ctrl2Apply (ram : Ram) (i : UInt16) : UInt8 :=
  bif i == 0x499 then (bif ram 0x754 != 0 then 1 else bif ram 0x714 == 0 then 0 else 2)
  else bif i == 0x45 && ram 0x57 != 0 then (bif ram 0x57 &&& 0x80 == 0 then 1 else 2)
  else ram i

/-- `PlayerHole` (`$B15D`–`$B1BA`) while Mario is not below the screen (`Player_Y_HighPos` `$B5` < 2 as a
signed compare): only the sprite-attribute byte `$3C4` loses bit 5 (behind the background) when he is low
(`$CE` ≥ `$40`) in an engine state ≥ 4 other than 5 and 7. -/
def holeNear (ram : Ram) : Bool := (ram 0xB5 - 2) &&& 0x80 != 0

def holeAttr (ram : Ram) : Bool := ram 0xCE ≥ 0x40 && ram 0x0E != 5 && ram 0x0E != 7 && ram 0x0E ≥ 4

def holeApply (ram : Ram) (i : UInt16) : UInt8 :=
  bif i == 0x3C4 && holeAttr ram then ram 0x3C4 &&& 0xDF else ram i

/-- `RelativePlayerPosition` (`$F12A`, called at `$B152` and `$AF13`): Mario's screen-relative position,
`Player_Rel_YPos` (`$3B8`) := `Player_Y_Position` (`$CE`) and `Player_Rel_XPos` (`$3AD`) :=
`Player_X_Position` (`$86`) − `ScreenLeft_X_Pos` (`$71C`). `$3B8` is not a model cell; the function writes it
so that it is the routine's exact RAM effect. -/
def relApply (ram : Ram) (i : UInt16) : UInt8 :=
  bif i == 0x3B8 then ram 0xCE else bif i == 0x3AD then ram 0x86 - ram 0x71C else ram i

/-- `PlayerMovementSubs`' first part (`$B329`): `CrouchingFlag` (`$714`) := 0 if Mario is small (`$754` ≠ 0);
else, on the ground (`$1D` = 0), the Down button (`$0B` bit 2); else unchanged. -/
def crouchApply (ram : Ram) (i : UInt16) : UInt8 :=
  bif i == 0x714 then (bif ram 0x754 != 0 then 0 else bif ram 0x1D != 0 then ram 0x714 else ram 0x0B &&& 4)
  else ram i

end Smb.Model.Play
