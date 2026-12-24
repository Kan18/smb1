import Smb.Data.ProofRom
import Smb.Exec.Game.Step
import Smb.Exec.Play.RomData
import Smb.Exec.Game.Enemy

/-!
# `Ext`, `ExtRel`, `KoopaFree` and the updaters outside the enemy loop

Definitions only; nothing about the ROM is proved here. The
enemy-loop rules (`front`'s movement and loads, the power-up's rise, the star flag's tasks) are not here.

`blocks` carries the pending-write bit (`Block_RepFlag ≠ 0`), so that
`blockMT` can tell a pending write from a pair that is only bouncing after its write;
the bounce bit, brick chunks untracked, the bounce's two-outcome end in `blockObj`.
-/
namespace Smb.Model.Game
open Smb.Model.Play Smb.Sim Smb.Exec.Game

/-! ## The type -/

/-- The power-up in slot 5 (`$1B = $2E`). -/
inductive PU where
  | none
  /-- `$23` d7 clear: kind `$39`, state `$23`, Y `$D4`, page `$73`, X `$8C`, all exact. -/
  | rising (kind st y page x : UInt8)
  /-- `$23` d7 set (moving): page·256 + X ≤ xMax. -/
  | out (kind : UInt8) (xMax : Nat)
deriving DecidableEq, Repr

/-- A live block object: the block-buffer cell, the metatile to write, whether
the write is pending (`Block_RepFlag ≠ 0`), and whether it is bouncing (low nybble of `Block_State` = 1). -/
structure BlkObj where
  cell : UInt16
  mt : UInt8
  pending : Bool
  bounce : Bool
deriving DecidableEq, Repr

/-- A block-object slot: `none` when neither pending nor bouncing (brick chunks are not tracked: option B). -/
abbrev Blk := Option BlkObj

structure Ext where
  /-- An upper bound on every event-capable enemy's X, in half-pixels; `none`: no bound. -/
  front : Option Nat := none
  pu : PU := .none
  /-- The `$31` slot's state, Y and interval timer (timer read only when `$746 ≥ 4`). -/
  starFlag : Option (UInt8 × UInt8 × UInt8) := none
  blocks : Blk × Blk := (none, none)
deriving DecidableEq, Repr

instance : Inhabited Ext := ⟨{}⟩

/-! ## The relation -/

/-- Normal play: the phase in which `Ext` is meaningful. -/
def playPhase (r : Ram) : Bool := r 0x770 == 1 && r 0x772 != 0

/-- A ROM byte (PRG, `$8000-$FFFF`). -/
def romb (a : UInt16) : UInt8 := Smb.Exec.Play.prg.get! (a &&& 0x7FFF).toNat

/-- `ScreenRight` in pixels. -/
def scrRight (r : Ram) : Nat := 256 * (r 0x71B).toNat + (r 0x71D).toNat

/-- The scan of the area's enemy data from the pointer `$E9/$EA` : every
record at or right of `ScreenRight` that can still load is a goomba, single or group (none in hard mode). -/
def kfScan (r : Ram) : Nat → UInt16 → Nat → Bool
  | 0, _, _ => true
  | n + 1, i, page =>
    let p : UInt16 := (r 0xE9).toUInt16 ||| ((r 0xEA).toUInt16 <<< 8)
    let b0 := romb (p + i)
    if b0 == 0xFF then true else
    let b1 := romb (p + i + 1)
    let row := b0 &&& 0x0F
    if row == 0x0F then kfScan r n (i + 2) (b1 &&& 0x3F).toNat else
    let page := if b1 &&& 0x80 != 0 then page + 1 else page
    let pos := 256 * page + (b0 &&& 0xF0).toNat
    if row == 0x0E then kfScan r n (i + 3) page else
    if b1 &&& 0x40 != 0 && r 0x6CC == 0 then kfScan r n (i + 2) page else
    let id := b1 &&& 0x3F
    let goomba := r 0x76A == 0 && (id == 6 || (0x37 ≤ id && id ≤ 0x3A))
    (decide (pos < scrRight r) || goomba) && kfScan r n (i + 2) page

def KoopaFree (r : Ram) : Prop := kfScan r 128 0 0 = true

instance (r : Ram) : Decidable (KoopaFree r) := by unfold KoopaFree; infer_instance

/-- Slot `x` can cause a stomp, injury or kill: flag set, d5 clear, and a goomba in state < 2 or a koopa (0, 1). -/
def evCap (r : Ram) (x : UInt16) : Bool :=
  r (0x0F + x) != 0 && r (0x1E + x) &&& 0x20 == 0 &&
    ((r (0x16 + x) == 6 && r (0x1E + x) < 2) || r (0x16 + x) == 0 || r (0x16 + x) == 1)

/-- Slot `x`'s X in half-pixels. -/
def hp (r : Ram) (x : UInt16) : Nat :=
  2 * (256 * (r (0x6E + x)).toNat + (r (0x87 + x)).toNat) + (if r (0x401 + x) ≥ 0x80 then 1 else 0)

def slots5 : List UInt16 := [0, 1, 2, 3, 4]

def FrontRel (r : Ram) : Option Nat → Prop
  | none => True
  | some f => KoopaFree r ∧ ∀ x ∈ slots5, evCap r x = true →
      r (0x16 + x) = 6 ∧ (r (0x58 + x) = 0x08 ∨ r (0x58 + x) = 0xF8) ∧ hp r x ≤ f

instance (r : Ram) (o : Option Nat) : Decidable (FrontRel r o) := by
  cases o <;> unfold FrontRel <;> infer_instance

def PURel (r : Ram) : PU → Prop
  | .none => ¬ (r 0x14 ≠ 0 ∧ r 0x1B = 0x2E ∧ r 0x23 ≠ 0)
  | .rising k s y p x => r 0x14 ≠ 0 ∧ r 0x1B = 0x2E ∧ r 0x39 = k ∧ r 0x23 = s ∧ s < 0x80 ∧
      r 0xD4 = y ∧ r 0x73 = p ∧ r 0x8C = x
  | .out k m => r 0x14 ≠ 0 ∧ r 0x1B = 0x2E ∧ r 0x39 = k ∧ r 0x23 ≥ 0x80 ∧
      256 * (r 0x73).toNat + (r 0x8C).toNat ≤ m

instance (r : Ram) (u : PU) : Decidable (PURel r u) := by
  cases u <;> unfold PURel <;> infer_instance

/-- The first slot holding the star flag (ID `$31`); at most one (measured). -/
def starFlagOf (r : Ram) : Option (UInt8 × UInt8 × UInt8) :=
  ([0, 1, 2, 3, 4, 5] : List UInt16).findSome? fun x =>
    if r (0x0F + x) != 0 && r (0x16 + x) == 0x31 then
      some (r (0x1E + x), r (0xCF + x), if r 0x746 ≥ 4 then r (0x796 + x) else 0)
    else none

/-- Block object `i` (option B): live iff pending (`Block_RepFlag` `$3EC+i` ≠ 0) or bouncing (low nybble
of `Block_State` `$26+i` = 1). Brick chunks (low nybble 2) are not tracked. -/
def blockOf (r : Ram) (i : UInt16) : Blk :=
  if r (0x3EC + i) != 0 || r (0x26 + i) &&& 0x0F == 1 then
    some ⟨0x500 + (r (0x3E6 + i)).toUInt16 + (r (0x3E4 + i)).toUInt16, r (0x3E8 + i), r (0x3EC + i) != 0,
      r (0x26 + i) &&& 0x0F == 1⟩
  else none

def blocksOf (r : Ram) : Blk × Blk := (blockOf r 0, blockOf r 1)

def ExtRel (r : Ram) (e : Ext) : Prop :=
  if playPhase r then
    FrontRel r e.front ∧ PURel r e.pu ∧ e.starFlag = starFlagOf r ∧ e.blocks = blocksOf r
  else e = {}

instance (r : Ram) (e : Ext) : Decidable (ExtRel r e) := by unfold ExtRel; infer_instance

def extRelB (r : Ram) (e : Ext) : Bool := decide (ExtRel r e)

/-- **Every RAM cell `ExtRel` reads** (`ExtCongr.lean` `extRel_congr`), 72 cells: `playPhase` ($770,
$772); `KoopaFree` (the pointer $E9/$EA, $6CC, $76A, `ScreenRight` $71B/$71D; its other reads are ROM bytes);
`FrontRel` on slots 0–4 ($0F, $1E, $16, $58, $6E, $87, $401 + x); `PURel` ($14, $1B, $39, $23, $D4, $73,
$8C); `starFlagOf` on slots 0–5 ($0F, $16, $1E, $CF, $796 + x, $746); `blocksOf` ($3EC, $26, $3E6, $3E4,
$3E8 + i, i = 0, 1). Every read is at a literal address or a literal slot offset: none is computed from RAM. -/
def extCells : List UInt16 :=
  [0x00F, 0x010, 0x011, 0x012, 0x013, 0x014, 0x016, 0x017, 0x018, 0x019, 0x01A, 0x01B, 0x01E, 0x01F, 0x020, 0x021, 0x022, 0x023, 0x026, 0x027, 0x039, 0x058, 0x059, 0x05A, 0x05B, 0x05C, 0x06E, 0x06F, 0x070, 0x071, 0x072, 0x073, 0x087, 0x088, 0x089, 0x08A, 0x08B, 0x08C, 0x0CF, 0x0D0, 0x0D1, 0x0D2, 0x0D3, 0x0D4, 0x0E9, 0x0EA, 0x3E4, 0x3E5, 0x3E6, 0x3E7, 0x3E8, 0x3E9, 0x3EC, 0x3ED, 0x401, 0x402, 0x403, 0x404, 0x405, 0x6CC, 0x71B, 0x71D, 0x746, 0x76A, 0x770, 0x772, 0x796, 0x797, 0x798, 0x799, 0x79A, 0x79B]

theorem extRelB_iff (r : Ram) (e : Ext) : extRelB r e = true ↔ ExtRel r e := decide_eq_true_iff

/-! ## The updaters outside the enemy loop -/

/-- `BrickQBlockMetatiles` (`smbdis.asm` 7362): the metatiles `BlockBumpedChk` matches. -/
def qMetatiles : List UInt8 := smbPrg% 0xBDE8 14

/-- `BumpBlock`'s jump-table index for metatile `m` (indices ≥ 9 minus 5), if matched. -/
def bumpIndex (m : UInt8) : Option Nat :=
  (qMetatiles.idxOf? m).map fun i => if i ≥ 9 then i - 5 else i

/-- The block-buffer cell the head hit marks with `$23` (`PlayerHeadCollision`), if any: a cell that `bgc` turns
into `$23`. -/
def hitCell (bgc : Ram → Ram) (r : Ram) : Option UInt16 :=
  let r' := bgc r
  ((List.range 0x1A0).map fun k => (0x500 + k.toUInt16 : UInt16)).find? fun c => r c != 0x23 && r' c == 0x23

/-- `Block_Metatile` for bumped metatile `m` (`PlayerHeadCollision` 7236–7259): no match: the metatile itself when
small, `$00` when big; a match: `$C4`, except a coin brick (`$58`, `$5D`) while its coin timer runs. -/
def bumpMetatile (r : Ram) (m : UInt8) : UInt8 :=
  match bumpIndex m with
  | none => if r 0x754 != 0 then m else 0
  | some _ =>
    if (m == 0x58 || m == 0x5D) && (r 0x6BC == 0 || r 0x79D != 0) then m else 0xC4

/-- The power-up `SetupPowerUp` puts in slot 5 for bump index `k`, from the head hit's inputs (`InitBlock_XY_Pos`,
`BlockYPosAdderData` `$04`/`$12`, `StrType`); `none`: no power-up (coin, vine, brick). -/
def spawnPU (r : Ram) (k : Nat) : Option PU :=
  let kind? : Option UInt8 :=
    if k == 0 || k == 4 then some (if r 0x756 ≥ 2 then 1 else r 0x756)
    else if k == 6 then some 2 else if k == 3 || k == 8 then some 3 else none
  kind?.map fun kind =>
    let mx : Nat := 256 * (r 0x6D).toNat + (r 0x86).toNat + 8
    let add : UInt8 := if r 0x714 != 0 || r 0x754 != 0 then 0x12 else 0x04
    .rising kind 1 (((r 0xCE + add) &&& 0xF0) - 8) (mx / 256).toUInt8 ((mx % 256).toUInt8 &&& 0xF0)

/-- A block object with its metatile write pending. -/
def blkPending : Blk → Bool
  | some o => o.pending
  | none => false

/-- **`ctrlE`**: the head hit, applied to the input of `F.d.bgc` (`bgc` is that function). The new block object goes
to slot `$3EE & 1` (`SprDataOffset_Ctrl`). A bounce (state `$11`: small, or a `BlockBumpedChk` metatile) keeps the
slot's pending bit (`BumpBlock` does not write `Block_RepFlag`); a brick hit by big Mario (state `$12`) is pending at
once (`BrickShatter`) and not bouncing. A mushroom/flower, star or 1-up block spawns the power-up; a vine block clears
`pu` (slot 5 becomes the vine). -/
def ctrlE (bgc : Ram → Ram) (e : Ext) (r : Ram) : Ext :=
  match hitCell bgc r with
  | none => e
  | some c =>
    let m := r c
    let bounce := r 0x754 != 0 || (bumpIndex m).isSome
    let s0 := r 0x3EE &&& 1 == 0
    let old := if s0 then e.blocks.1 else e.blocks.2
    let b : Blk := some ⟨c, bumpMetatile r m, if bounce then blkPending old else true, bounce⟩
    let blocks := if s0 then (b, e.blocks.2) else (e.blocks.1, b)
    let pu := match bumpIndex m with
      | some k => (match spawnPU r k with
        | some p => p
        | none => if k == 5 then .none else e.pu)
      | none => e.pu
    { e with blocks := blocks, pu := pu }

/-- One block object's two-outcome update at `$AF19`: a pending write waits (`VRAM_Buffer1` busy, not tracked), or
writes and is no longer pending; the entry then goes unless it still bounces. -/
def blockMT1 (b : Blk) (r : Ram) : List (Ram × Blk) :=
  match b with
  | some o =>
    if o.pending then
      [(r, b), (r.set o.cell o.mt, if o.bounce then some { o with pending := false } else none)]
    else [(r, b)]
  | none => [(r, b)]

/-- **`blockMT`** (`BlockObjMT_Updater`, `$AF19`, slot 1 then slot 0), applied to its input RAM. -/
def blockMT (e : Ext) (r : Ram) : List (Ram × Ext) :=
  (blockMT1 e.blocks.2 r).flatMap fun o1 =>
    (blockMT1 e.blocks.1 o1.1).map fun o0 => (o0.1, { e with blocks := (o0.2, o1.2) })

/-- One slot of `BlockObjectsCore` (`$AF1C`) on `E`: a bounce goes on, or ends (`BouncingBlockHandler`: state 0
and `Block_RepFlag` := 1 together), the end's run being loose (the ROM's is the 14th call, `BLOCKS.md` §1). -/
def blockObj1 (b : Blk) : List Blk :=
  match b with
  | some o => if o.bounce then [b, some { o with pending := true, bounce := false }] else [b]
  | none => [b]

/-- **`blockObj`** (`BlockObjectsCore`, `$AF1C`, slot 1 then slot 0): the identity on the model's RAM (no `Mcell`
is written), outcomes on `e.blocks`. -/
def blockObj (e : Ext) (r : Ram) : List (Ram × Ext) :=
  (blockObj1 e.blocks.2).flatMap fun b1 =>
    (blockObj1 e.blocks.1).map fun b0 => (r, { e with blocks := (b0, b1) })

/-- **The timers row**: the long timer loop of `timersApply` runs (it reaches
`$7A3`, so the interval timers `$796`–`$7A2` go down): not paused (`$776` bit 0), `TimerControl` `$747` 0 or 1, and
`IntervalTimerControl` `$77F` − 1 negative. A run where the timers row does not run at all has no handler run. -/
def timersRuns (r : Ram) : Bool :=
  r 0x776 &&& 1 == 0 && !(r 0x747 != 0 && r 0x747 - 1 != 0) && (r 0x77F - 1) &&& 0x80 != 0

/-- One timer cell through the loop: down by 1 if the loop runs and it is not 0. -/
def tdec (c : Bool) (v : UInt8) : UInt8 := if c && v != 0 then v - 1 else v

/-- `e` with the star flag's timer ticked as `tdec c`. -/
def tickE (c : Bool) (e : Ext) : Ext :=
  { e with starFlag := e.starFlag.map fun (s, y, t) => (s, y, tdec c t) }

/-- **`timersE`**: the star flag's timer at the timers row, from the row's input `r` (after `pauseSt`). No `$746`
test: below task 4 `ExtRel` holds the timer as 0, which `tdec` keeps. -/
def timersE (e : Ext) (r : Ram) : Ext := tickE (timersRuns r) e

/-- **`engEndE`**: the area parser's star-flag load, applied to the input of `F.d.engEnd`. `starLoad r` is the
parser's decision that `CastleObject` loads the star flag on this run (open: from `engEnd` model). -/
def engEndE (starLoad : Ram → Bool) (e : Ext) (r : Ram) : Ext :=
  if starLoad r then { e with starFlag := some (0, 0x90, 0) } else e

/-- **`flag`**: `FlagpoleRoutine` with `$41C` untracked: the two outcomes `$41C = 0` and `≠ 0` (`flagF` is
`F.d.flag`). Off the slide `flagF` does not read `$41C`, so the two coincide on the tracked cells. -/
def flagO (flagF : Ram → Ram) (e : Ext) (r : Ram) : List (Ram × Ext) :=
  [(flagF (r.set 0x41C 0), e), (flagF (r.set 0x41C 1), e)]

/-- The game `FnsG` over `FnsO Ext`, with `starLoad` open. -/
def fnsG (F : FnsO Ext) (starLoad : Ram → Bool) : FnsG Ext :=
  { o := { F with blockObj := blockObj }, ctrlE := ctrlE F.d.bgc, blockMT := blockMT, engEndE := engEndE starLoad, flag := flagO F.d.flag }

/-! ## The power-up in slot 5 -/

/-- Mario's X (page·256 + X). -/
def marioX (r : Ram) : Nat := 256 * (r 0x6D).toNat + (r 0x86).toNat

/-- `HandlePowerUpCollision` (11237-11280) on the model cells, for `PowerUpType` `k`: `EraseEnemyObject` (`$1B` := 0),
then mushroom/flower by `PlayerStatus` (`UpToSuper`/`UpToFiery` → `SetPRout`), star (`$79F` := `$23`), 1-up (the
floatey number only: its later `$75A` + 1 is **not** modelled). -/
def collect (k : UInt8) (r : Ram) : Ram :=
  let r := r.set 0x1B 0
  if k < 2 then
    if r 0x756 == 0 then ((((r.set 0x756 1).set 0x0E 9).set 0x1D 0).set 0x747 0xFF).set 0x775 0
    else if r 0x756 == 1 then ((((r.set 0x756 2).set 0x0E 0x0C).set 0x1D 0).set 0x747 0xFF).set 0x775 0
    else r
  else if k == 2 then r.set 0x79F 0x23
  else r

/-- The collection's guard: `PlayerEnemyCollision`'s `$09` even and `$0E` = 8 (no star or injury-timer test: the
power-up branches off before them), and Mario's X at most the power-up's X bound + 16 (the boxes give + 12:
`BoundBoxCtrlData` row 3 is +2..+`$0E`, Mario's left edge +2 or +3; the margin covers the screen-edge clamps). -/
def collectOk (xmax : Nat) (r : Ram) : Bool :=
  r 0x09 &&& 1 == 0 && r 0x0E == 8 && decide (marioX r ≤ xmax + 16)

/-- The live power-up's outcomes after its own update (`RunPUSubs`): it stays, is erased offscreen
(`OffscreenBoundsCheck` → `EraseEnemyObject`: `$1B` := 0; loose: any run), or is collected. -/
def puLive (k : UInt8) (xmax : Nat) (pu : PU) (e : Ext) (r : Ram) : List (Ram × Ext) :=
  [(r, { e with pu := pu }), (r.set 0x1B 0, { e with pu := .none })] ++
    (if collectOk xmax r then [(collect k r, { e with pu := .none })] else [])

/-- **`PowerUpObjHandler`** (7159-7212) on `e.pu`, slot 5, the last of the enemy loop. Rising (state < `$80`):
on runs with `$09 & 3 = 0` the Y goes down by 1 and the state up by 1, and from state `$11` it becomes moving
(`.out` with the X as its bound); exact. The collision and offscreen check run from state 6 on. Moving: the X speed
is always ±`$10` (`SteadM`, `EnemyBGCXSpdData`), so the X goes up by at most 1 a run (a bound; the flower and a
frozen engine do not move, which the bound covers). -/
def puStep (e : Ext) (r : Ram) : List (Ram × Ext) :=
  match e.pu with
  | .none => [(r, e)]
  | .rising k s y p x =>
    if r 0x09 &&& 3 == 0 then
      if s ≥ 0x11 then puLive k (256 * p.toNat + x.toNat) (.out k (256 * p.toNat + x.toNat)) e r
      else if s + 1 ≥ 6 then puLive k (256 * p.toNat + x.toNat) (.rising k (s + 1) (y - 1) p x) e r
      else [(r, { e with pu := .rising k (s + 1) (y - 1) p x })]
    else if s ≥ 6 then puLive k (256 * p.toNat + x.toNat) e.pu e r
    else [(r, e)]
  | .out k m => puLive k (m + 1) (.out k (m + 1)) e r

private def enemiesWithTimer (timer : Ram → Smb.Exec.Game.SF → Smb.Exec.Game.SF)
    (withStomp : Bool) (e : Ext) (r : Ram) : List (Ram × Ext) :=
  (loopOuts e r).flatMap fun (r1, e1) =>
    (starFlagTasks (timer r1 e1.starFlag) r1).flatMap fun (r2, sf) =>
      let e2 := { e1 with starFlag := sf }
      ((r2, e2) :: ((if withStomp && stompOk e2.front r2 then [(stomp r2, e2)] else []) ++
        (if hurtOk r2 then [(hurt r2, e2)] else []) ++ (if dieOk r2 then [(die r2, e2)] else []))).flatMap
        fun (r3, e3) => puStep e3 r3

/-- **The enemy slot**: `loopOuts` (the empty loop's row: unchanged, or the area-pointer pair) as
the "no event" base; on each, the star flag's timer tick and `RunStarFlagObj`; then the contact events of slots 0-4
(none, the stomp, hurt and die: the C guards, no location rule, `e` unchanged); then the power-up in slot 5
(`puStep`). Not modelled: `front`'s update, the 1-up's payout, enemy-loop effects on tracked cells
beyond these (an enemy over a bounced `$23` cell). -/
def enemiesE (withStomp : Bool) (e : Ext) (r : Ram) : List (Ram × Ext) :=
  enemiesWithTimer sfTick withStomp e r

/-- Enemy processing when the handler has already applied `timersE` at $80F0.
The star-flag task reads the stored interval timer directly. -/
def enemiesAfterTimers (withStomp : Bool) : Ext → Ram → List (Ram × Ext) :=
  enemiesWithTimer (fun _ sf => sf) withStomp

/-- Waiting for the castle interval timer is an enemy outcome after the
timer row. The contact loop may choose no event. -/
theorem enemiesAfterTimers_wait (stomp : Bool) {e : Ext} {r : Ram} {s y t : UInt8}
    (hs : e.starFlag = some (s,y,t)) (ht : t ≠ 0) (hp : e.pu = .none)
    (task : r 0x746 = 4) : (r,e) ∈ enemiesAfterTimers stomp e r := by
  unfold enemiesAfterTimers enemiesWithTimer
  apply List.mem_flatMap.mpr ⟨(r,e),by simp [loopOuts],?_⟩
  apply List.mem_flatMap.mpr ⟨(r,some (s,y,t)),by simp [starFlagTasks,hs,task,ht],?_⟩
  have restore : ({e with starFlag := some (s,y,t)} : Ext) = e := by rw [← hs]
  simp only [restore]
  apply List.mem_flatMap.mpr ⟨(r,e),List.mem_cons_self,?_⟩
  simp [puStep,hp]

/-! ## the narrow tests on `E` (`ExtLinks.lean`) -/

/-- `blockMT` narrow branch is right (`$3EC` = `$3ED` = 0). -/
def blockMTT (e : Ext) : Bool := !blkPending e.blocks.1 && !blkPending e.blocks.2
/-- A block object that is bouncing. -/
def blkBounce : Blk → Bool
  | some o => o.bounce
  | none => false

/-- No entry bouncing: `blockObj` is the identity on `e`. Gives `noBounce` on the machine. -/
def blockObjT (e : Ext) : Bool := !blkBounce e.blocks.1 && !blkBounce e.blocks.2

/-- The machine has no bouncing block object (`LinksW.blockObj` will state the same body). -/
def noBounce (x : Ram) : Bool := (x 0x26 &&& 0xF != 1) && (x 0x27 &&& 0xF != 1)

end Smb.Model.Game
