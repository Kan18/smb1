/-!
# Restated `Routine` definitions (library `SmbExec`, compiled)

The ported `Smb.Routine` files hold proofs (`bv_decide`), so this library cannot import them. The definitions the
play model needs from them are restated here, unchanged, in namespace `Smb.Exec.Routine`; `Smb.Sim.ExecEq` proves
each equal to its original (`rfl`). Sources: `BlockBuffer`, `Climb`, `ImposeGravity`, `ScrollDefs`, `FootCheck`,
`FootCheckCall`, `SideCheck`, and the three `Smb.Routine` definitions of `Smb.Model.Play.Bgc`.
-/
namespace Smb.Exec.Routine

set_option linter.unusedVariables false

/-! ### From `Smb.Exec.Routine.BlockBuffer` -/

def bbXAdd (prg : UInt16 → UInt8) (y : UInt8) : UInt8 := prg ((0xE3B0 + y.toUInt16) &&& 0x7FFF)

def bbYAdd (prg : UInt16 → UInt8) (y : UInt8) : UInt8 := prg ((0xE3CC + y.toUInt16) &&& 0x7FFF)

def bbXPos (ram : UInt16 → UInt8) (x : UInt8) : UInt8 := ram ((0x86 + x).toUInt16 &&& 0x7FF)

def bbYPos (ram : UInt16 → UInt8) (x : UInt8) : UInt8 := ram ((0xCE + x).toUInt16 &&& 0x7FF)

def bbPage (ram : UInt16 → UInt8) (x : UInt8) : UInt8 := ram ((0x6D + x).toUInt16 &&& 0x7FF)

/-- `$05`: the probe's horizontal pixel within the page. -/
def bbXSum (prg ram : UInt16 → UInt8) (x y : UInt8) : UInt8 := bbXAdd prg y + bbXPos ram x

/-- Block-buffer column, 0–31. -/
def bbColumn (prg ram : UInt16 → UInt8) (x y : UInt8) : UInt8 :=
  let c : UInt8 := bif (bbXAdd prg y).toUInt16 + (bbXPos ram x).toUInt16 > 0xFF then 1 else 0
  (((bbPage ram x + c) &&& 1) <<< 4) ||| (bbXSum prg ram x y >>> 4)

/-- `$06`: low byte of the column's address. -/
def bbLo (prg ram : UInt16 → UInt8) (x y : UInt8) : UInt8 :=
  let col := bbColumn prg ram x y
  (col &&& 0x0F) + (bif col >>> 4 == 0 then 0x00 else 0xD0)

/-- `$02`: the row's offset in the block buffer. -/
def bbRow (prg ram : UInt16 → UInt8) (x y : UInt8) : UInt8 :=
  ((bbYPos ram x + bbYAdd prg y) &&& 0xF0) - 0x20

def bbAddr (prg ram : UInt16 → UInt8) (x y : UInt8) : UInt16 :=
  ((0x05 : UInt16) <<< 8 ||| (bbLo prg ram x y).toUInt16) + (bbRow prg ram x y).toUInt16

/-- The metatile found (`$03` and `A`). -/
def bbTile (prg ram : UInt16 → UInt8) (x y : UInt8) : UInt8 := ram (bbAddr prg ram x y &&& 0x7FF)

/-! ### From `Smb.Exec.Routine.Climb` -/

/-- `ClimbMTileUpperExt` (`$DF96`): per palette (bits 7–6 of the metatile), the first metatile
that counts as climbable (or not solid): `$24`, `$6D`, `$8A`, `$C6`. -/
def climbExt (t : UInt8) : UInt8 :=
  bif t < 0x40 then 0x24 else bif t < 0x80 then 0x6D else bif t < 0xC0 then 0x8A else 0xC6

/-- Metatiles from the climbable ones of their group upward (`CheckForClimbMTiles`). -/
def climbable (t : UInt8) : Bool := decide (climbExt t ≤ t)

/-! ### From `Smb.Exec.Routine.ImposeGravity` -/

def dummyIdx (x : UInt8) : UInt16 := (0x416 + x.toUInt16) &&& 0x7FF

def yForceIdx (x : UInt8) : UInt16 := (0x433 + x.toUInt16) &&& 0x7FF

def ySpeedIdx (x : UInt8) : UInt16 := (0x9F + x).toUInt16 &&& 0x7FF

def yPosIdx (x : UInt8) : UInt16 := (0xCE + x).toUInt16 &&& 0x7FF

def yHighIdx (x : UInt8) : UInt16 := (0xB5 + x).toUInt16 &&& 0x7FF

/-- Vertical position, 16.8 fixed point. -/
def ypos24 (ram : UInt16 → UInt8) (x : UInt8) : UInt32 :=
  ((ram (yHighIdx x)).toUInt32 <<< 16) ||| ((ram (yPosIdx x)).toUInt32 <<< 8) ||| (ram (dummyIdx x)).toUInt32

/-- Vertical velocity, 8.8 fixed point. -/
def yvel16 (ram : UInt16 → UInt8) (x : UInt8) : UInt16 :=
  ((ram (ySpeedIdx x)).toUInt16 <<< 8) ||| (ram (yForceIdx x)).toUInt16

def sext16 (v : UInt16) : UInt32 := bif 0x8000 ≤ v then v.toUInt32 ||| 0xFFFF0000 else v.toUInt32

/-- The intended velocity update: add gravity `down`, clamp at `max`; if `aIn ≠ 0`, subtract
`up` and clamp at `-max`. Comparisons are true signed comparisons of the speed byte. -/
def gravityVel (aIn down up mx : UInt8) (v : UInt16) : UInt16 :=
  let v1 := v + down.toUInt16
  let v1 := bif mx.toBitVec.sle (v1 >>> 8).toUInt8.toBitVec && (0x80 ≤ v1.toUInt8 : Bool)
    then mx.toUInt16 <<< 8 else v1
  bif aIn == 0 then v1 else
  let v2 := v1 - up.toUInt16
  let neg := 0 - mx
  bif (v2 >>> 8).toUInt8.toBitVec.slt neg.toBitVec && (v2.toUInt8 < 0x80 : Bool)
    then (neg.toUInt16 <<< 8) ||| 0xFF else v2

/-! ### From `Smb.Exec.Routine.ScrollDefs` -/

/-- The high byte of `edge − object` (page difference minus the borrow from the pixels). -/
def edgePageDiff (ex ep ox op : UInt8) : UInt8 := ep - op - (bif ex < ox then 1 else 0)

/-- The offscreen bits for one edge (`right`: `y = 1`, the right edge; else the left one).
Page difference negative: table index `DefaultXOnscreenOfs[y]`; zero and pixel difference
`d < $38`: `DividePDiff` gives index `d >> 3` (right) or `8 + d >> 3` (left); otherwise
`DefaultXOnscreenOfs[y + 1]`. -/
def offBits (right : Bool) (ex ep ox op : UInt8) : UInt8 :=
  let d := ex - ox
  let pd := edgePageDiff ex ep ox op
  bif pd &&& 0x80 != 0 then (bif right then 0xFF else 0x00)
  else bif pd == 0 && d < 0x38 then
    (bif right then (0x7F : UInt8) >>> (d >>> 3) else ~~~((0x7F : UInt8) >>> (d >>> 3)))
  else (bif right then 0x00 else 0xFF)

/-- Does this edge's test call `DividePDiff` (page difference 0)? -/
def offDiv (ex ep ox op : UInt8) : Bool := edgePageDiff ex ep ox op == 0

def objX (ram : UInt16 → UInt8) (x : UInt8) : UInt8 := ram ((0x86 + x).toUInt16 &&& 0x7FF)

def objPage (ram : UInt16 → UInt8) (x : UInt8) : UInt8 := ram ((0x6D + x).toUInt16 &&& 0x7FF)

/-- Right-edge bits (`ScreenRight_X_Pos` `$071D`, `ScreenRight_PageLoc` `$071B`). -/
def gxoR (ram : UInt16 → UInt8) (x : UInt8) : UInt8 :=
  offBits true (ram 0x71D) (ram 0x71B) (objX ram x) (objPage ram x)

/-- Left-edge bits (`ScreenLeft_X_Pos` `$071C`, `ScreenLeft_PageLoc` `$071A`). -/
def gxoL (ram : UInt16 → UInt8) (x : UInt8) : UInt8 :=
  offBits false (ram 0x71C) (ram 0x71A) (objX ram x) (objPage ram x)

/-- `A` on return. -/
def gxoBits (ram : UInt16 → UInt8) (x : UInt8) : UInt8 :=
  bif gxoR ram x != 0 then gxoR ram x else gxoL ram x

def gxoCalled (ram : UInt16 → UInt8) (x : UInt8) : Bool :=
  offDiv (ram 0x71D) (ram 0x71B) (objX ram x) (objPage ram x) ||
  (gxoR ram x == 0 && offDiv (ram 0x71C) (ram 0x71A) (objX ram x) (objPage ram x))

/-- RAM on return: `$04 := X`, `$07` := the last pixel difference, and when `DividePDiff` ran,
`$05 := 8`, `$06 := $38` and its return address on the stack. -/
def gxoRam (x sp : UInt8) (ram : UInt16 → UInt8) (i : UInt16) : UInt8 :=
  let c := gxoCalled ram x
  bif i == 4 then x
  else bif i == 7 then (bif gxoR ram x != 0 then ram 0x71D - objX ram x else ram 0x71C - objX ram x)
  else bif c && i == 5 then 8
  else bif c && i == 6 then 0x38
  else bif c && i == (0x100 ||| sp.toUInt16) &&& 0x7FF then 0xF2
  else bif c && i == (0x100 ||| (sp + 255).toUInt16) &&& 0x7FF then 0x1D
  else ram i

/-- `Player_X_Scroll` after the platform force (`Platform_X_Scroll`, `$03A1`) is added. -/
def scrPxs (ram : UInt16 → UInt8) : UInt8 := ram 0x6FF + ram 0x3A1

/-- Does the screen scroll this frame? -/
def scrolls (ram : UInt16 → UInt8) : Bool :=
  ram 0x723 == 0 && ram 0x755 ≥ 0x50 && ram 0x785 == 0 && (scrPxs ram - 1) &&& 0x80 == 0

/-- `ScrollAmount` when the screen scrolls. -/
def scrAmt (ram : UInt16 → UInt8) : UInt8 :=
  bif ram 0x755 ≥ 0x70 then scrPxs ram else bif scrPxs ram ≥ 2 then scrPxs ram - 1 else scrPxs ram

/-- The screen edges after the scroll (unchanged when the screen does not scroll). -/
def scrLeftX (ram : UInt16 → UInt8) : UInt8 :=
  bif scrolls ram then ram 0x71C + scrAmt ram else ram 0x71C

def scrLeftPage (ram : UInt16 → UInt8) : UInt8 :=
  bif scrolls ram then
    ram 0x71A + (bif (ram 0x71C).toUInt16 + (scrAmt ram).toUInt16 > 0xFF then 1 else 0)
  else ram 0x71A

def scrRightX (ram : UInt16 → UInt8) : UInt8 :=
  bif scrolls ram then scrLeftX ram + 0xFF else ram 0x71D

def scrRightPage (ram : UInt16 → UInt8) : UInt8 :=
  bif scrolls ram then scrLeftPage ram + (bif scrLeftX ram != 0 then 1 else 0) else ram 0x71B

/-- RAM at `ChkPOffscr` (`$B000`), apart from the stack (whose two bytes written here are
overwritten by the next `jsr`). -/
def scrMid (ram : UInt16 → UInt8) (i : UInt16) : UInt8 :=
  let s := scrolls ram
  bif i == 0x6FF then scrPxs ram
  else bif i == 0x775 then (bif s then scrAmt ram else 0)
  else bif s && i == 0x73D then ram 0x73D + scrAmt ram
  else bif s && (i == 0x71C || i == 0x73F) then scrLeftX ram
  else bif s && i == 0x71A then scrLeftPage ram
  else bif s && i == 0 then scrLeftPage ram &&& 1
  else bif s && i == 0x778 then (ram 0x778 &&& 0xFE) ||| (scrLeftPage ram &&& 1)
  else bif s && i == 0x71D then scrRightX ram
  else bif s && i == 0x71B then scrRightPage ram
  else bif s && i == 0x795 then 8
  else ram i

/-- Mario's offscreen bits (`$00` on return). -/
def scrBits (ram : UInt16 → UInt8) : UInt8 := gxoBits (scrMid ram) 0

def clampLeft (ram : UInt16 → UInt8) : Bool := scrBits ram &&& 0x80 != 0

def clampRight (ram : UInt16 → UInt8) : Bool := scrBits ram &&& 0x80 == 0 && scrBits ram &&& 0x20 != 0

def clampX (ram : UInt16 → UInt8) : UInt8 :=
  bif clampLeft ram then scrLeftX ram else scrRightX ram - 0x10

def clampPage (ram : UInt16 → UInt8) : UInt8 :=
  bif clampLeft ram then scrLeftPage ram
  else scrRightPage ram - (bif scrRightX ram < 0x10 then 1 else 0)

/-- `Player_X_Speed := 0`: a clamp, unless the held direction (`Left_Right_Buttons`, `$0C`)
is exactly away from that edge. -/
def stopsSpeed (ram : UInt16 → UInt8) : Bool :=
  (clampLeft ram && ram 0x0C != 1) || (clampRight ram && ram 0x0C != 2)

/-- RAM on return. -/
def scrollRam (sp : UInt8) (ram : UInt16 → UInt8) (i : UInt16) : UInt8 :=
  let c := clampLeft ram || clampRight ram
  bif i == 0x3A1 then 0
  else bif i == 0 then scrBits ram
  else bif c && i == 0x86 then clampX ram
  else bif c && i == 0x6D then clampPage ram
  else bif stopsSpeed ram && i == 0x57 then 0
  else bif i == (0x100 ||| sp.toUInt16) &&& 0x7FF then 0xB0
  else bif i == (0x100 ||| (sp + 255).toUInt16) &&& 0x7FF then 0x04
  else gxoRam 0 (sp + 254) (scrMid ram) i

/-! ### From `Smb.Exec.Routine.FootCheck` -/

/-- `$EB`: the block-buffer adder offset for the collision box (`BlockBufferAdderData[Y]`). -/
def bbOffset (prg : UInt16 → UInt8) (y : UInt8) : UInt8 := prg ((0xE3AD + y.toUInt16) &&& 0x7FFF)

/-- `CheckForCoinMTiles`. -/
def coinTile (t : UInt8) : Bool := t == 0xC2 || t == 0xC3

/-- `CheckForSolidMTiles`: at least `SolidMTileUpperExt` of the metatile's palette group. -/
def solidTile (t : UInt8) : Bool :=
  let ext : UInt8 := bif t >>> 6 == 0 then 0x10 else bif t >>> 6 == 1 then 0x61 else
    bif t >>> 6 == 2 then 0x88 else 0xC4
  ext ≤ t

/-- The metatile above Mario's head. -/
def headTile (prg ram : UInt16 → UInt8) (y : UInt8) : UInt8 := bbTile prg ram 0 (bbOffset prg y)

/-- Low enough on the screen for the head probe: `Player_Y_Position ≥ PlayerBGUpperExtent[size + crouch]`. -/
def headProbed (prg ram : UInt16 → UInt8) : Bool :=
  prg ((0xDC62 + (ram 0x754 + bif ram 0x714 == 0 then 0 else 1).toUInt16) &&& 0x7FFF) ≤ ram 0xCE

/-- The head touches a coin (→ `AwardTouchedCoin`). -/
def headCoin (prg ram : UInt16 → UInt8) (y : UInt8) : Bool :=
  headProbed prg ram && coinTile (headTile prg ram y)

/-- Rising into a non-empty metatile with the head (the probe's row offset at least 4). -/
def headBlocked (prg ram : UInt16 → UInt8) (y : UInt8) : Bool :=
  let t := headTile prg ram y
  headProbed prg ram && t != 0 && !coinTile t && 0x80 ≤ ram 0x9F && 4 ≤ ram 0xCE &&& 0x0F

/-- The block is hit (`PlayerHeadCollision`: bump or break it): not solid, not a water level,
no block bouncing. -/
def headHit (prg ram : UInt16 → UInt8) (y : UInt8) : Bool :=
  headBlocked prg ram y && !solidTile (headTile prg ram y) && ram 0x74E != 0 && ram 0x784 == 0

/-- The head bump (`NYSpd`): rising into a solid metatile, or a water level, or a block still
bouncing. -/
def headBumps (prg ram : UInt16 → UInt8) (y : UInt8) : Bool :=
  headBlocked prg ram y && (solidTile (headTile prg ram y) || ram 0x74E == 0 || ram 0x784 != 0)

/-- `Player_Y_Speed` after the head check. -/
def headSpeed (prg ram : UInt16 → UInt8) (y : UInt8) : UInt8 := bif headBumps prg ram y then 1 else ram 0x9F

/-! ### From `Smb.Exec.Routine.FootCheckCall` -/

/-- The metatiles under the left and right foot. -/
def footTileL (prg ram : UInt16 → UInt8) (y : UInt8) : UInt8 := bbTile prg ram 0 (bbOffset prg y + 1)

def footTileR (prg ram : UInt16 → UInt8) (y : UInt8) : UInt8 := bbTile prg ram 0 (bbOffset prg y + 2)

/-- The one `ChkFootMTile` examines: the left foot's, or if that is empty the right foot's. -/
def footTile (prg ram : UInt16 → UInt8) (y : UInt8) : UInt8 :=
  bif footTileL prg ram y == 0 then footTileR prg ram y else footTileL prg ram y

/-- The foot probes run (Mario above `$CF`; the prologue already returns otherwise) and find something. -/
def footProbed (prg ram : UInt16 → UInt8) (y : UInt8) : Bool := ram 0xCE < 0xCF && footTile prg ram y != 0

/-- A foot touches a coin (→ `AwardTouchedCoin`). -/
def footCoin (prg ram : UInt16 → UInt8) (y : UInt8) : Bool :=
  ram 0xCE < 0xCF && (coinTile (footTileL prg ram y) || footTileL prg ram y == 0 && coinTile (footTileR prg ram y))

/-- Standing ground under the feet: `footGround` with the speed after the head check. -/
def footSolid (prg ram : UInt16 → UInt8) (y : UInt8) : Bool :=
  let t := footTile prg ram y
  footProbed prg ram y && !climbable t && headSpeed prg ram y < 0x80 && t != 0xC5 && t != 0x5F && t != 0x60 &&
    ram 0x70E == 0

/-- The axe under the feet, not rising (→ `HandleAxeMetatile`). -/
def footAxeAt (prg ram : UInt16 → UInt8) (y : UInt8) : Bool :=
  footProbed prg ram y && headSpeed prg ram y < 0x80 && footTile prg ram y == 0xC5

/-- Mario lands: feet in rows 0–4 of a solid metatile. -/
def lands (prg ram : UInt16 → UInt8) (y : UInt8) : Bool := footSolid prg ram y && ram 0xCE &&& 0x0F < 5

/-- Mario's feet are deeper in the metatile: `ImpedePlayerMove` instead of landing. -/
def impeded (prg ram : UInt16 → UInt8) (y : UInt8) : Bool := footSolid prg ram y && 5 ≤ ram 0xCE &&& 0x0F

/-- Landing with Down held on the warp-pipe top (→ the pipe entry in `HandlePipeEntry`). -/
def pipeEntryAt (prg ram : UInt16 → UInt8) (y : UInt8) : Bool :=
  lands prg ram y && ram 0x0B &&& 4 != 0 && footTileR prg ram y == 0x11 && footTileL prg ram y == 0x10

/-! ### From `Smb.Exec.Routine.SideCheck` -/

/-- Is Mario moving into the wall on `side` (`$00`: 1 = a wall at the right-side probes,
anything else = the left)? Sign tests of `speed` and `speed − 1`: speed 0 counts as moving into
either wall, speed `$80` into neither. -/
def impedeInto (side : UInt8) (ram : UInt16 → UInt8) : Bool :=
  bif side == 1 then ram 0x57 &&& 0x80 == 0 else (ram 0x57 - 1) &&& 0x80 != 0

/-- `ImpedePlayerMove`'s RAM effect, entered with `$00 = side` (the stack is not touched). -/
def impedeRam (side : UInt8) (ram : UInt16 → UInt8) (i : UInt16) : UInt8 :=
  let pos : UInt16 :=
    ((ram 0x6D).toUInt16 <<< 8 ||| (ram 0x86).toUInt16) + (bif side == 1 then 0xFFFF else 1)
  bif i == 0x490 then ram 0x490 &&& (bif side == 1 then 0xFE else 0xFD)
  else bif impedeInto side ram then
    (bif i == 0x57 then 0 else bif i == 0x785 then 0x10 else bif i == 0x86 then pos.toUInt8
     else bif i == 0x6D then (pos >>> 8).toUInt8 else bif i == 0 then (bif side == 1 then 0xFF else 0)
     else ram i)
  else ram i

/-- Hidden coin / 1-up block (`ChkInvisibleMTiles`): the side check ignores it. -/
def hiddenBlock (t : UInt8) : Bool := t == 0x5F || t == 0x60

/-- A jumpspring metatile while the jumpspring is animating: the side check ignores it. -/
def springBusy (t : UInt8) (ram : UInt16 → UInt8) : Bool := (t == 0x67 || t == 0x68) && ram 0x70E != 0

/-- `CheckSideMTiles` stops Mario (calls `ImpedePlayerMove`) at metatile `t`, given that `t` is
not a coin, not climbable and not a side pipe entry. -/
def blocksSide (t : UInt8) (ram : UInt16 → UInt8) : Bool := !hiddenBlock t && !springBusy t ram

/-- Mario's metatile at side probe `k` of `DoPlayerSideCheck` (adder offset `$EB + k`): 3 and 4
are his left side (upper, lower), 5 and 6 his right side. -/
def sideTile (prg ram : UInt16 → UInt8) (k : UInt8) : UInt8 := bbTile prg ram 0 (ram 0xEB + k)

def isCoin (t : UInt8) : Bool := t == 0xC2 || t == 0xC3

/-- The bottom of a sideways pipe (`$6C`, `$1F`) while Mario is in the normal state and facing
right: `CheckSideMTiles` starts the side pipe entry. -/
def pipeEntry (ram : UInt16 → UInt8) (t : UInt8) : Bool :=
  ram 0x1D == 0 && ram 0x33 == 1 && (t == 0x6C || t == 0x1F)

/-- Heights at which the upper probes (3, 5) and the lower probes (4, 6) run. -/
def upperProbes (ram : UInt16 → UInt8) : Bool := decide (0x20 ≤ ram 0xCE) && decide (ram 0xCE < 0xE4)

def lowerProbes (ram : UInt16 → UInt8) : Bool := decide (8 ≤ ram 0xCE) && decide (ram 0xCE < 0xD0)

/-- Excludes `HandleCoinMetatile`: a coin at a probe that runs (collected, `GiveOneCoin`). -/
def noSideCoin (prg ram : UInt16 → UInt8) : Bool :=
  (!upperProbes ram || !isCoin (sideTile prg ram 3) && !isCoin (sideTile prg ram 5)) &&
  (!lowerProbes ram || !isCoin (sideTile prg ram 4) && !isCoin (sideTile prg ram 6))

/-- Excludes `HandleClimbing`: a climbable or other non-solid metatile (`climbable`: vine,
flagpole, …) at a lower probe that runs. At an upper probe the code itself skips them. -/
def noSideClimb (prg ram : UInt16 → UInt8) : Bool :=
  !lowerProbes ram || !climbable (sideTile prg ram 4) && !climbable (sideTile prg ram 6)

/-- Excludes the side pipe entry (`PipeDwnS`, see `pipeEntry`) at a probe that runs. -/
def noSidePipeEntry (prg ram : UInt16 → UInt8) : Bool :=
  (!upperProbes ram || !pipeEntry ram (sideTile prg ram 3) && !pipeEntry ram (sideTile prg ram 5)) &&
  (!lowerProbes ram || !pipeEntry ram (sideTile prg ram 4) && !pipeEntry ram (sideTile prg ram 6))

/-- An upper probe finds a wall: a solid metatile other than the top of a sideways pipe. -/
def upperHit (t : UInt8) : Bool := t != 0 && t != 0x1C && t != 0x6B && !climbable t

/-- The probe that ends the side check (0: none). Pass 1 probes the left side, pass 2 the right;
a lower probe stops at any nonzero metatile. -/
def sideHitProbe (prg ram : UInt16 → UInt8) : UInt8 :=
  let h := ram 0xCE
  bif decide (0xE4 ≤ h) then 0
  else bif decide (0x20 ≤ h) && upperHit (sideTile prg ram 3) then 3
  else bif decide (h < 8) || decide (0xD0 ≤ h) then 0
  else bif sideTile prg ram 4 != 0 then 4
  else bif decide (0x20 ≤ h) && upperHit (sideTile prg ram 5) then 5
  else bif sideTile prg ram 6 != 0 then 6
  else 0

/-- `$00` for `ImpedePlayerMove`: 2 for a wall on the left, 1 on the right. -/
def sideOf (prg ram : UInt16 → UInt8) : UInt8 := bif sideHitProbe prg ram < 5 then 2 else 1

/-- The side check calls `ImpedePlayerMove`. -/
def sideBlocks (prg ram : UInt16 → UInt8) : Bool :=
  sideHitProbe prg ram != 0 && blocksSide (sideTile prg ram (sideHitProbe prg ram)) ram

/-! ### From `Smb.Model.Play.Bgc` (namespace `Smb.Routine`) -/

/-- Ground under the feet, before `ChkFootMTile`'s jumpspring-animation test (`footSolid` without `$70E = 0`). -/
def footStop (prg ram : UInt16 → UInt8) (y : UInt8) : Bool :=
  let t := footTile prg ram y
  footProbed prg ram y && !climbable t && headSpeed prg ram y < 0x80 && t != 0xC5 && t != 0x5F && t != 0x60

/-- Ground under the feet while a jumpspring animates: `InitSteP` only. -/
def springHold (prg ram : UInt16 → UInt8) (y : UInt8) : Bool := footStop prg ram y && ram 0x70E != 0

/-- Landing on a jumpspring metatile (`ChkForLandJumpSpring`): excluded (`bgcRest`). -/
def springLand (prg ram : UInt16 → UInt8) (y : UInt8) : Bool :=
  lands prg ram y && (footTile prg ram y == 0x67 || footTile prg ram y == 0x68)

end Smb.Exec.Routine
