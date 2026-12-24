import Smb.Exec.Play.Step

/-!
# The player routines other than `PlayerCtrlRoutine` (library `SmbExec`, compiled)

Definitions only, on `Ram`, transcribed from the ROM and checked against `smbdis.asm`. Where the ROM
reuses `PlayerCtrlRoutine` (through `AutoControlPlayer`), the definition calls `ctrlPart F`; where it reuses
`ScrollHandler`, `F.scroll`. Tested by the TAS replay.

Cells written outside `Mcell` (kept so that each function is the routine's RAM effect on what it models):
`EventMusicQueue` `$FC`, `Player_SprAttrib` `$3C4`, `DisableScreenFlag` `$774`, `Sprite0HitDetectFlag` `$722`,
`StarInvincibleTimer` `$79F`. Cells read outside `Mcell`: `$3C4` (routine 7, the pipe intro only, not modelled),
`$774` (incremented), `CoinTallyFor1Ups` `$748` (routine 5, level -4 only).
Not modelled, a `none` result: routine 7's pipe intro (`PlayerEntranceCtrl` 6/7) and vine entry (`JoypadOverride`);
routine 0's vine (`JoypadOverride`) and water (`AreaType` 0) setups. `GetPlayerColors` (routine 0) writes only the
VRAM buffer at `$300+`, outside `Mcell`, and is left out.
-/
namespace Smb.Exec.Game
open Smb.Model.Play Smb.Sim

/-- A PRG byte (`$8000-$FFFF`). -/
def prgb (a : UInt16) : UInt8 := Smb.Exec.Play.prg.get! (a &&& 0x7FFF).toNat

/-- `AutoControlPlayer` (`$B0E6`): `SavedJoypadBits` := `a`, then `PlayerCtrlRoutine`. -/
def autoCtrl (F : Fns) (a : UInt8) (r : Ram) : Ram := ctrlPart F (r.set 0x6FC a)

/-- `ChgAreaMode`: `DisableScreenFlag` + 1, `OperMode_Task` := 0, `Sprite0HitDetectFlag` := 0. -/
def chgAreaMode (r : Ram) : Ram := ((r.set 0x774 (r 0x774 + 1)).set 0x772 0).set 0x722 0

/-- `ChgAreaPipe` with mode `y`: `ChangeAreaTimer` − 1; at 0, `AltEntranceControl` := `y` and `ChgAreaMode`. -/
def chgAreaPipe (y : UInt8) (r : Ram) : Ram :=
  let t := r 0x6DE - 1
  if t = 0 then chgAreaMode ((r.set 0x6DE t).set 0x752 y) else r.set 0x6DE t

/-- `LoadAreaPointer` (`WorldAddrOffsets` `$9CB4`, `AreaAddrOffsets` `$9CBC`): `AreaPointer`, `AreaType`. -/
def loadAreaPointer (r : Ram) : Ram :=
  let p := prgb (0x9CBC + (prgb (0x9CB4 + (r 0x75F).toUInt16) + r 0x760).toUInt16)
  (r.set 0x750 p).set 0x74E ((p &&& 0x60) >>> 5)

/-- `NextArea`: `AreaNumber` + 1, `LoadAreaPointer`, `FetchNewGameTimerFlag` + 1, `ChgAreaMode`, `HalfwayPage` := 0,
`EventMusicQueue` := `Silence`. -/
def nextArea (r : Ram) : Ram :=
  let r := loadAreaPointer (r.set 0x760 (r 0x760 + 1))
  ((chgAreaMode (r.set 0x757 (r 0x757 + 1))).set 0x75B 0).set 0xFC 0x80

/-- `PlayerEndLevel` after its `AutoControlPlayer` (`$B2A7`–`$B2F5`): the castle music, `ChkStop`, `RdyNextA`. -/
def endLevelTail (r : Ram) : Ram :=
  let r := if r 0xCE ≥ 0xAE ∧ r 0x723 ≠ 0 then (r.set 0xFC 0x20).set 0x723 0 else r
  let r := if r 0x490 &&& 1 = 0 then (if r 0x746 = 0 then r.set 0x746 1 else r).set 0x3C4 0x20 else r
  if r 0x746 ≠ 5 then r else
  let r := r.set 0x75C (r 0x75C + 1)
  let r := if r 0x75C = 3 ∧ r 0x748 ≥ prgb (0xB2C2 + (r 0x75F).toUInt16) then r.set 0x75D (r 0x75D + 1) else r
  nextArea r

/-- **Routine 5, `PlayerEndLevel`**: `AutoControlPlayer` with right held, then its tail. -/
def playerEndLevel (F : Fns) (r : Ram) : Ram := endLevelTail (autoCtrl F 1 r)

/-- `EnterSidePipe`'s set-up: `Player_X_Speed` := 8 and right held, or 0 and nothing held on a 16-pixel boundary. -/
def sidePipeJoy (r : Ram) : UInt8 := if r 0x86 &&& 0x0F = 0 then 0 else 1

/-- **Routine 2, `SideExitPipeEntry`**: `EnterSidePipe`, then `ChgAreaPipe` with mode 2. -/
def sideExitPipeEntry (F : Fns) (r : Ram) : Ram :=
  chgAreaPipe 2 (autoCtrl F (sidePipeJoy r) (r.set 0x57 (if sidePipeJoy r = 0 then 0 else 8)))

/-- **Routine 3, `VerticalPipeEntry`**: Mario down one pixel, `ScrollHandler`, then `ChgAreaPipe` with mode 0 (warp
zone), 2 (castle) or 1. -/
def verticalPipeEntry (F : Fns) (r : Ram) : Ram :=
  let y : UInt8 := if r 0x6D6 ≠ 0 then 0 else if r 0x74E = 3 then 2 else 1
  chgAreaPipe y (F.scroll (r.set 0xCE (r 0xCE + 1)))

/-- `PlayerRdy`: routine 8 next, facing right, `AltEntranceControl`, `DisableCollisionDet`, `JoypadOverride` := 0. -/
def playerRdy (r : Ram) : Ram :=
  ((((r.set 0x0E 8).set 0x33 1).set 0x752 0).set 0x716 0).set 0x758 0

/-- **Routine 7, `PlayerEntrance`**; `none` on the pipe intro and the vine entry (not modelled). -/
def playerEntrance (F : Fns) (r : Ram) : Option Ram :=
  if r 0x752 = 2 then
    if r 0x758 ≠ 0 then none
    else
      let r := r.set 0xCE (r 0xCE + 0xFF)
      some (if r 0xCE < 0x91 then playerRdy r else r)
  else if r 0xCE < 0x30 then some (autoCtrl F 0 r)
  else if r 0x710 = 6 ∨ r 0x710 = 7 then none
  else some (playerRdy r)

/-- **Routine 0, `Entrance_GameTimerSetup`** (`GetPlayerColors` left out: VRAM buffer only); `none` on the vine
and water set-ups. -/
def entranceSetup (r : Ram) : Option Ram :=
  if r 0x758 ≠ 0 ∨ r 0x74E = 0 then none else
  let r := (((((r.set 0x6D (r 0x71A)).set 0x70A 0x28).set 0x33 1).set 0xB5 1).set 0x1D 0)
  let r := ((r.set 0x490 (r 0x490 - 1)).set 0x75B 0).set 0x704 0
  let y := r 0x752
  let x := if y ≥ 2 then prgb (0x9118 + y.toUInt16) else r 0x710
  let r := ((r.set 0x86 (prgb (0x9116 + y.toUInt16))).set 0xCE (prgb (0x911C + x.toUInt16))).set 0x3C4
    (prgb (0x9125 + x.toUInt16))
  let ts := r 0x715
  let r := if ts ≠ 0 ∧ r 0x757 ≠ 0 then
      ((((r.set 0x7F8 (prgb (0x912D + ts.toUInt16))).set 0x7FA 1).set 0x7F9 0).set 0x757 0).set 0x79F 0
    else r
  some (r.set 0x0E 7)

end Smb.Exec.Game
