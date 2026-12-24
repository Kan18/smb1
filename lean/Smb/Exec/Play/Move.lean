import Smb.Exec.Play.Ram

/-!
# Player movement: `MovePlayerHorizontally`, `PlayerPhysicsSub`

One function per ROM routine, from the bytes it reads to the bytes it writes, transliterated from
the ROM and checked against
`smbdis.asm`. Where a write is left out (the jump sound queue `$FF`, swimming) the function has
it, so that it is exactly the ROM. Scratch bytes (`$00`-`$02`) and the stack are not modelled: the
routine theorems (`Smb.Sim.Move`) state agreement outside them.

`…Apply : Ram → Ram` writes a function's outputs into a RAM image. The composition never unfolds a
function or an `apply` (they are `@[irreducible]`); it uses `…_get` lemmas (the value at a written cell)
and `…_respects` (the result depends on the argument only through the cells read).
-/
namespace Smb.Model.Play

/-! ## `MovePlayerHorizontally` (`$BF09`) -/

/-- Outputs: `Player_X_MoveForce $400`, `Player_X_Position $86`, `Player_PageLoc $6D`, and `A` (the whole
pixels moved, which the caller stores in `Player_X_Scroll $6FF`). -/
structure MphOut where
  mf : UInt8
  x : UInt8
  page : UInt8
  a : UInt8

/-- Inputs: `JumpspringAnimCtrl $70E`, `Player_X_Speed $57`, `$400`, `$86`, `$6D`. Mario's 24-bit
position gains 16 times the sign-extended speed; nothing moves while a jumpspring animates. -/
@[irreducible] def movePlayerHorizontally (js v mf x page : UInt8) : MphOut :=
  if js ≠ 0 then ⟨mf, x, page, js⟩ else
  let lo := v <<< 4
  let hi : UInt8 := if v >>> 4 < 8 then v >>> 4 else (v >>> 4) ||| 0xF0
  let sgn : UInt8 := if hi < 0x80 then 0 else 0xFF
  let f : UInt16 := mf.toUInt16 + lo.toUInt16
  let c : UInt8 := (f >>> 8).toUInt8
  let xs : UInt16 := x.toUInt16 + hi.toUInt16 + c.toUInt16
  ⟨f.toUInt8, xs.toUInt8, page + sgn + (xs >>> 8).toUInt8, c + hi⟩

def mphOf (r : Ram) : MphOut := movePlayerHorizontally (r 0x70E) (r 0x57) (r 0x400) (r 0x86) (r 0x6D)

@[irreducible] def mphApply (r : Ram) : Ram :=
  ((r.set 0x400 (mphOf r).mf).set 0x86 (mphOf r).x).set 0x6D (mphOf r).page

/-! ## `PlayerPhysicsSub` (`$B450`), not climbing: the jump part, then `X_Physics` (`$B51C`) -/

/-- The jump class: the speed class on land, 5 or 6 in water. -/
def jumpClass (swim whirl xabs : UInt8) : UInt8 :=
  if swim ≠ 0 then (if whirl ≠ 0 then 6 else 5) else
  if xabs < 0x09 then 0 else if xabs < 0x10 then 1 else if xabs < 0x19 then 2 else
  if xabs < 0x1C then 3 else 4

/-- Entry `c` of a 7-entry table (`JumpMForceData` and the others). -/
def tbl7 (t0 t1 t2 t3 t4 t5 t6 c : UInt8) : UInt8 :=
  if c = 0 then t0 else if c = 1 then t1 else if c = 2 then t2 else if c = 3 then t3 else
  if c = 4 then t4 else if c = 5 then t5 else t6

/-- Entry `c` of a 3-entry table. -/
def tbl3 (t0 t1 t2 c : UInt8) : UInt8 := if c = 0 then t0 else if c = 1 then t1 else t2

/-- Inputs of the jump part. -/
structure JumpIn where
  js : UInt8      -- JumpspringAnimCtrl $70E
  ab : UInt8      -- A_B_Buttons $0A
  prevAB : UInt8  -- PreviousA_B_Buttons $0D
  state : UInt8   -- Player_State $1D
  swim : UInt8    -- SwimmingFlag $704
  jsTimer : UInt8 -- JumpSwimTimer $782
  ySpeed : UInt8  -- Player_Y_Speed $9F
  yHigh : UInt8   -- Player_Y_HighPos $B5
  y : UInt8       -- Player_Y_Position $CE
  xAbs : UInt8    -- Player_XSpeedAbsolute $700
  whirl : UInt8   -- Whirlpool_Flag $47D
  size : UInt8    -- PlayerSize $754

/-- Does a jump (or swim stroke) start? -/
def JumpIn.starts (i : JumpIn) : Bool :=
  i.js == 0 && i.ab &&& 0x80 != 0 && i.prevAB &&& 0x80 == 0 &&
  (i.state == 0 || (i.swim != 0 && (i.jsTimer != 0 || i.ySpeed < 0x80)))

/-- Outputs of a jump start: `JumpSwimTimer $782`, `Player_YMF_Dummy $416`, `Player_Y_MoveForce $433`,
`JumpOrigin_Y_HighPos $707`, `JumpOrigin_Y_Position $708`, `Player_State $1D`, `DiffToHaltJump $706`,
`VerticalForce $709`, `VerticalForceDown $70A`, `Player_Y_Speed $9F`, the sound queue `$FF`. -/
structure JumpOut where
  ymf : UInt8
  vf : UInt8
  vfd : UInt8
  ySpeed : UInt8
  sound : UInt8

@[irreducible] def jumpStart (i : JumpIn) : JumpOut :=
  let c := jumpClass i.swim i.whirl i.xAbs
  ⟨tbl7 0x00 0x00 0x00 0x00 0x00 0x80 0x00 c, tbl7 0x20 0x20 0x1E 0x28 0x28 0x0D 0x04 c,
   tbl7 0x70 0x70 0x60 0x90 0x90 0x0A 0x09 c,
   if i.swim ≠ 0 ∧ i.y < 0x14 then 0 else tbl7 0xFC 0xFC 0xFC 0xFB 0xFB 0xFE 0xFF c,
   if i.swim ≠ 0 then 0x04 else if i.size = 0 then 0x01 else 0x80⟩

def jumpInOf (r : Ram) : JumpIn :=
  ⟨r 0x70E, r 0x0A, r 0x0D, r 0x1D, r 0x704, r 0x782, r 0x9F, r 0xB5, r 0xCE, r 0x700, r 0x47D, r 0x754⟩

@[irreducible] def jumpApply (r : Ram) : Ram :=
  if (jumpInOf r).starts then
    let o := jumpStart (jumpInOf r)
    (((((((((((r.set 0x782 0x20).set 0x416 0).set 0x433 o.ymf).set 0x707 (r 0xB5)).set 0x708 (r 0xCE)).set 0x1D 1)
      ).set 0x706 1).set 0x709 o.vf).set 0x70A o.vfd).set 0x9F o.ySpeed).set 0xFF o.sound
  else r

/-- Inputs of `X_Physics`. -/
structure XPhysIn where
  state : UInt8   -- Player_State $1D
  xAbs : UInt8    -- Player_XSpeedAbsolute $700
  areaType : UInt8 -- AreaType $74E
  lr : UInt8      -- Left_Right_Buttons $0C
  movDir : UInt8  -- Player_MovingDir $45
  ab : UInt8      -- A_B_Buttons $0A
  runTimer : UInt8 -- RunningTimer $783
  runSpeed : UInt8 -- RunningSpeed $703
  engine : UInt8  -- GameEngineSubroutine $0E
  facing : UInt8  -- PlayerFacingDir $33

/-- Outputs: `MaximumLeftSpeed $450`, `MaximumRightSpeed $456`, `FrictionAdderLow $702`,
`FrictionAdderHigh $701`, `RunningTimer $783`. -/
structure XPhysOut where
  maxL : UInt8
  maxR : UInt8
  frLo : UInt8
  frHi : UInt8
  runTimer : UInt8

/-- `x_physics` : speed class `y`, friction class `z`. -/
@[irreducible] def xPhysics (i : XPhysIn) : XPhysOut :=
  let running : Bool :=
    if i.state ≠ 0 then 0x19 ≤ i.xAbs
    else i.areaType ≠ 0 && i.lr == i.movDir && (i.ab &&& 0x40 != 0 || i.runTimer != 0)
  let y : UInt8 := if running then 0 else if i.state = 0 ∧ i.areaType = 0 then 2 else 1
  let z : UInt8 := if running then 0 else if i.runSpeed ≠ 0 ∨ 0x21 ≤ i.xAbs then 2 else 1
  let fr := tbl3 0xE4 0x98 0xD0 z
  ⟨tbl3 0xD8 0xE8 0xF0 y,
   if i.engine = 7 then 0x0C else tbl3 0x28 0x18 0x10 y,
   if i.facing ≠ i.movDir then fr <<< 1 else fr,
   if i.facing ≠ i.movDir then fr >>> 7 else 0,
   if i.state = 0 ∧ i.areaType ≠ 0 ∧ i.lr = i.movDir ∧ i.ab &&& 0x40 ≠ 0 then 0x0A else i.runTimer⟩

def xPhysInOf (r : Ram) : XPhysIn :=
  ⟨r 0x1D, r 0x700, r 0x74E, r 0x0C, r 0x45, r 0x0A, r 0x783, r 0x703, r 0x0E, r 0x33⟩

@[irreducible] def xPhysApply (r : Ram) : Ram :=
  let o := xPhysics (xPhysInOf r)
  ((((r.set 0x450 o.maxL).set 0x456 o.maxR).set 0x702 o.frLo).set 0x701 o.frHi).set 0x783 o.runTimer

/-- `PlayerPhysicsSub` when not climbing. -/
def physicsApply (r : Ram) : Ram := xPhysApply (jumpApply r)

/-! ## `GetPlayerAnimSpeed` (`$B58F`) -/

/-- Outputs: `PlayerAnimTimerSet $70C`, `RunningSpeed $703`, `Player_X_Speed $57`, `Player_X_MoveForce2 $705`,
`Player_MovingDir $45`. -/
structure AnimOut where
  timerSet : UInt8
  runSpeed : UInt8
  speed : UInt8
  mf2 : UInt8
  movDir : UInt8

/-- `get_player_anim_speed`. Inputs: `Player_XSpeedAbsolute $700`, `SavedJoypadBits $6FC`, `$45`,
`PlayerFacingDir $33`, `$57`, `$705`, `$703`. `PlayerAnimTimerSet` is left out. -/
@[irreducible] def animSpeed (xAbs sb movDir facing speed mf2 runSpeed : UInt8) : AnimOut :=
  let ts : UInt8 := if 0x1C ≤ xAbs then 2 else if 0x0E ≤ xAbs then 4 else 7
  if 0x1C ≤ xAbs then ⟨ts, xAbs, speed, mf2, movDir⟩
  else if sb &&& 0x7F = 0 then ⟨ts, runSpeed, speed, mf2, movDir⟩
  else if sb &&& 0x03 = movDir then ⟨ts, 0, speed, mf2, movDir⟩
  else if 0x0B ≤ xAbs then ⟨ts, runSpeed, speed, mf2, movDir⟩
  else ⟨ts, runSpeed, 0, 0, facing⟩

def animOf (r : Ram) : AnimOut := animSpeed (r 0x700) (r 0x6FC) (r 0x45) (r 0x33) (r 0x57) (r 0x705) (r 0x703)

@[irreducible] def animApply (r : Ram) : Ram :=
  ((((r.set 0x70C (animOf r).timerSet).set 0x703 (animOf r).runSpeed).set 0x57 (animOf r).speed).set 0x705
    (animOf r).mf2).set 0x45 (animOf r).movDir

/-! ## `ImposeFriction` (`$B5CC`) -/

/-- Outputs: `Player_X_MoveForce2 $705`, `Player_X_Speed $57`, `Player_XSpeedAbsolute $700`. -/
structure FricOut where
  mf2 : UInt8
  speed : UInt8
  xAbs : UInt8

/-- `impose_friction`, with `A` (the caller's `Left_Right_Buttons`) as `lr`. Inputs: `Player_CollisionBits
$490`, `$57`, `$705`, `FrictionAdderLow $702`, `FrictionAdderHigh $701`, `MaximumRightSpeed $456`,
`MaximumLeftSpeed $450`. Direction 1 (`LeftFrict`) adds, 2 subtracts, 0: the speed is 0 and nothing moves. -/
@[irreducible] def imposeFriction (lr coll speed mf2 lo hi maxR maxL : UInt8) : FricOut :=
  let a := lr &&& coll
  let dir : UInt8 := if a ≠ 0 then (if a &&& 1 ≠ 0 then 1 else 2)
    else if speed = 0 then 0 else if speed < 0x80 then 2 else 1
  if dir = 0 then ⟨mf2, speed, 0⟩
  else if dir = 1 then
    let f : UInt16 := mf2.toUInt16 + lo.toUInt16
    let r : UInt8 := speed + hi + (f >>> 8).toUInt8
    if (r - maxR) &&& 0x80 = 0 then ⟨f.toUInt8, maxR, maxR⟩
    else ⟨f.toUInt8, r, if r &&& 0x80 ≠ 0 then 0 - r else r⟩
  else
    let r : UInt8 := speed - hi - (if mf2 < lo then 1 else 0)
    let r := if (r - maxL) &&& 0x80 ≠ 0 then maxL else r
    ⟨mf2 - lo, r, if r &&& 0x80 ≠ 0 then 0 - r else r⟩

def fricOf (lr : UInt8) (r : Ram) : FricOut :=
  imposeFriction lr (r 0x490) (r 0x57) (r 0x705) (r 0x702) (r 0x701) (r 0x456) (r 0x450)

@[irreducible] def fricApply (lr : UInt8) (r : Ram) : Ram :=
  ((r.set 0x705 (fricOf lr r).mf2).set 0x57 (fricOf lr r).speed).set 0x700 (fricOf lr r).xAbs

/-! ## `OnGroundStateSub` (`$B35A`): the composition -/

/-- `GetPlayerAnimSpeed`; `PlayerFacingDir := Left_Right_Buttons` if one is held; `ImposeFriction` with
`A = Left_Right_Buttons`; `MovePlayerHorizontally`; `Player_X_Scroll $6FF := A`. -/
@[irreducible] def onGroundApply (r : Ram) : Ram :=
  let r1 := animApply r
  let r2 := if r 0x0C = 0 then r1 else r1.set 0x33 (r 0x0C)
  let r3 := fricApply (r 0x0C) r2
  (mphApply r3).set 0x6FF (mphOf r3).a

end Smb.Model.Play
