import Smb.Model.Play.Move
import Smb.Routine.ImposeGravity

/-!
# Mario in the air: `JumpSwimSub` (`$B376`) and `FallingSub` (`$B36D`), not swimming

```
JumpSwimSub:  if Y_Speed ≥ 0, or (A not held this and last frame and JumpOrigin_Y − Y ≥ DiffToHaltJump):
                VerticalForce := VerticalForceDown
FallingSub:   VerticalForce := VerticalForceDown
LRAir:        if left/right held: ImposeFriction (A = Left_Right_Buttons)
              MovePlayerHorizontally; Player_X_Scroll := A
              if GameEngineSubroutine = $0B: VerticalForce := $28
              MovePlayerVertically: ImposeGravity, X = 0, gravity VerticalForce, maximum 4, no upward part
```

`gravApply` is `ImposeGravity` for Mario with `A = 0` (`Smb.Routine.gravityRam` without the scratch and stack
bytes). The swimming path (`SwimmingFlag $704 ≠ 0`) and the jumpspring (`$70E ≠ 0`) are not modelled here.
-/
namespace Smb.Model.Play
open Smb.Routine

/-- `VerticalForce := VerticalForceDown` in `JumpSwimSub`. -/
def airFall (r : Ram) : Bool :=
  r 0x9F < 0x80 || (r 0x0A &&& 0x80 &&& r 0x0D == 0 && r 0x708 - r 0xCE ≥ r 0x706)

def jsPreApply (r : Ram) : Ram := if airFall r = true then r.set 0x709 (r 0x70A) else r

/-- `ImposeGravity` for Mario (`X = 0`, `A = 0`, gravity `$709`, maximum 4). -/
def gravApply (r : Ram) : Ram :=
  let pos := (ypos24 r 0 + sext16 (yvel16 r 0)) &&& 0xFFFFFF
  let vel := gravityVel 0 (r 0x709) 0 4 (yvel16 r 0)
  ((((r.set 0x416 pos.toUInt8).set 0xCE (pos >>> 8).toUInt8).set 0xB5 (pos >>> 16).toUInt8).set 0x433
    vel.toUInt8).set 0x9F (vel >>> 8).toUInt8

/-- `LRAir` to the end of `MovePlayerVertically`. -/
def airApply (r : Ram) : Ram :=
  let r1 := if r 0x0C = 0 then r else fricApply (r 0x0C) r
  let r2 := (mphApply r1).set 0x6FF (mphOf r1).a
  let r3 := if r 0x0E = 0x0B then r2.set 0x709 0x28 else r2
  gravApply r3

def jumpSwimApply (r : Ram) : Ram := airApply (jsPreApply r)

def fallingApply (r : Ram) : Ram := airApply (r.set 0x709 (r 0x70A))

end Smb.Model.Play
