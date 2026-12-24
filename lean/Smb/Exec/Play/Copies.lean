import Smb.Exec.Play.Routine
import Smb.Exec.Play.Move
import Smb.Exec.Play.Cart
import Smb.Exec.Play.GameTimer

/-!
# Restated model definitions (library `SmbExec`, compiled), namespace `Smb.Exec.Play`

These depend on the restated `Routine` definitions (`Smb.Exec.Play.Routine`), so they cannot move under their own
names without changing what the proofs about them (`Sim/Bgc/*`, `AirSeg`, `ScrollSeg`, `SpikeInv`, `model`'s
`Bound/SpeedPlay`) unfold to. They are copies, unchanged; `Smb.Sim.ExecEq` proves each equal to its original
(`rfl`): `Smb.Model.Play` Air (`gravApply` … `fallingApply`), `scrollApply`, the `bgc*` functions;
`Smb.Sim.Mcell` (`Stage.lean`, left alone: its dependents include `Leaf.Engine`, `Leaf.HeadColl`, `Reader`);
`withPair`/`pairOf` (`Leaf/EnemyLoop.lean`, generated); and the `Flag` functions, which read the ROM
through `cart`: here `Smb.Exec.Play.cart`, on the ROM copy (`Smb.Exec.Play.RomData`; a compiled `SmbExec` module
cannot refer to the constant `Smb.prg`).
-/
namespace Smb.Exec.Play
open Smb.Model.Play Smb.Exec.Routine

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

/-- `ScrollHandler`'s effect on the model RAM. -/
def scrollApply (r : Ram) : Ram := fun i =>
  bif i < 8 || (0x180 ≤ i && i ≤ 0x1F9) then r i else Smb.Exec.Routine.scrollRam 0xF5 r i

/-- The prologue does not leave at once (`$716`, `$0E`). -/
def bgcEnter (r : Ram) : Bool := r 0x716 == 0 && r 0x0E != 0x0B && decide (4 ≤ r 0x0E)

/-- The prologue goes on to the foot check. -/
def bgcGo (r : Ram) : Bool := bgcEnter r && r 0xB5 == 1 && decide (r 0xCE < 0xCF)

/-- The prologue's writes. -/
def bgcPre (r : Ram) : Ram := fun i =>
  bif bgcEnter r && i == 0x1D then
    (bif r 0x704 != 0 then 1 else bif r 0x1D == 0 || r 0x1D == 3 then 2 else r 0x1D)
  else bif bgcEnter r && r 0xB5 == 1 && i == 0x490 then 0xFF
  else r i

/-- `ChkCollSize`. -/
def bgcY (r : Ram) : UInt8 := bif r 0x714 != 0 || r 0x754 != 0 then 2 else bif r 0x704 != 0 then 1 else 0

/-- The foot check on the model cells (head check, `ChkFootMTile`, landing or the foot impede). -/
def footApply (q : Ram) (y : UInt8) : Ram := fun i =>
  let L := lands cart q y
  bif i == 0x1D then (bif L || springHold cart q y then 0 else q 0x1D)
  else bif i == 0xCE then (bif L then q 0xCE &&& 0xF0 else q 0xCE)
  else bif i == 0x9F then (bif L then 0 else headSpeed cart q y)
  else bif i == 0x433 || i == 0x484 then (bif L then 0 else q i)
  else bif (i == 0x490 || i == 0x57 || i == 0x785 || i == 0x86 || i == 0x6D) && impeded cart q y then
    impedeRam (q 0x45) q i
  else q i

/-- The side check's RAM: the foot check's, with `$EB` = the box's adder offset. -/
def bgcSideRam (q : Ram) (y : UInt8) : Ram := fun i => bif i == 0xEB then bbOffset cart y else footApply q y i

/-- The cells the covered paths write (besides scratch, `$EB`, `$FE`/`$FF` and the stack). -/
def bgcW : List UInt16 := [0x1D, 0x490, 0xCE, 0x9F, 0x433, 0x484, 0x57, 0x785, 0x86, 0x6D]

/-- The RAM after `PlayerBGCollision` on the covered paths, on `bgcW` (elsewhere unchanged). -/
def bgcRaw (r : Ram) : Ram :=
  let q := bgcPre r
  let y := bgcY q
  let f := footApply q y
  bif !bgcGo r then q
  else bif impeded cart q y then f
  else bif sideBlocks cart (bgcSideRam q y) then impedeRam (sideOf cart (bgcSideRam q y)) f
  else f

def bgcApply (r : Ram) : Ram := fun i => bif bgcW.contains i then bgcRaw r i else r i

/-- **The path condition** (at `$B15A`, on the model RAM): the covered paths. Decided by the block buffer:
`headCoin`, `headHit` (with `$9F`, `$74E`, `$784`), `footCoin`, `footAxeAt`, `pipeEntryAt` (with `$0B`), `springLand`,
`noSideCoin`, `noSideClimb`, `noSidePipeEntry` (with `$1D`, `$33`); by Mario's state alone: `bgcGo` and
`impeded`'s row test. -/
def bgcOk (r : Ram) : Bool :=
  let q := bgcPre r
  let y := bgcY q
  let s := bgcSideRam q y
  !bgcGo r ||
    (!headCoin cart q y && !headHit cart q y && !footCoin cart q y && !footAxeAt cart q y &&
      !pipeEntryAt cart q y && !springLand cart q y &&
      (impeded cart q y || noSideCoin cart s && noSideClimb cart s && noSidePipeEntry cart s))

/-- The model's cells: those tracked in play, plus the cells the functions read
outside it (`$47D`, `$6FC`, `$6FD`), and the flag's `Y` `$D4` and sub-step `$41C` (`T_FLAG`: the slide's length). -/
def Mcell (i : UInt16) : Bool :=
  i == 0x09 || (0x0A ≤ i && i ≤ 0x0E) || i == 0x1B || i == 0x1D || i == 0x33 || i == 0x45 || i == 0x57 ||
  i == 0x6D || i == 0x86 || i == 0x9F || i == 0xB5 || i == 0xCE || i == 0xD4 || i == 0x10F || i == 0x3A1 || i == 0x3AD ||
  i == 0x400 || i == 0x416 || i == 0x41C || i == 0x433 || i == 0x450 || i == 0x456 || i == 0x47D || i == 0x490 ||
  (0x500 ≤ i && i ≤ 0x6A0) || i == 0x6D6 || i == 0x6D7 || i == 0x6DE || i == 0x6FC || i == 0x6FD || i == 0x6FF ||
  (0x700 ≤ i && i ≤ 0x710) || i == 0x712 || (0x714 ≤ i && i ≤ 0x716) ||
  (0x71A ≤ i && i ≤ 0x71F) || i == 0x723 || i == 0x725 || i == 0x726 || i == 0x733 || i == 0x73C ||
  i == 0x73D || i == 0x73F || i == 0x743 || i == 0x746 || i == 0x747 || i == 0x74E || i == 0x74F ||
  (0x750 ≤ i && i ≤ 0x764) || i == 0x766 || i == 0x767 || (0x769 ≤ i && i ≤ 0x76B) || i == 0x770 ||
  i == 0x772 || i == 0x775 || i == 0x776 || i == 0x777 || i == 0x77A || i == 0x77F || i == 0x780 || (0x781 ≤ i && i ≤ 0x785) ||
  i == 0x787 || i == 0x789 || i == 0x78F || i == 0x795 || i == 0x79E || i == 0x79F || i == 0x7A0 || i == 0x7A2 ||
  (0x7F8 ≤ i && i ≤ 0x7FA) || i == 0x7FC || i == 0x7FD

/-- The pair the store at `$C242` writes for the area: the cursor-0 record's (b1, b2 & `$1F`). This is
(`$C2`, `$00`) on the surface (`$74E` = 1) and (`$A5`, `$0A`) in the bonus room. The bonus case is reached only past
`$C1D5`. -/
def pairOf (r : UInt16 → UInt8) : UInt8 × UInt8 := if r 0x74E = 1 then (0xC2, 0x00) else (0xA5, 0x0A)

/-- `r` with (`$750`, `$751`) set to `p`. -/
def withPair (r : UInt16 → UInt8) (p : UInt8 × UInt8) : UInt16 → UInt8 :=
  fun a => if a = 0x750 then p.1 else if a = 0x751 then p.2 else r a

/-- `ram[a] := v`. -/
def setR (r : Ram) (a : UInt16) (v : UInt8) : Ram := fun i => if i = a then v else r i

/-- The flag is in slot 5. -/
def flagHere (r : Ram) : Bool := r 0x1B == 0x30

/-- The slide runs this frame (`FlagPost.sliding`). -/
def flagSliding (r : Ram) : Bool := flagHere r && r 0x0E == 4 && r 0x1D == 3

/-- The slide is over (`FlagPost.slideDone`). -/
def flagDone (r : Ram) : Bool := decide (0xAA ≤ r 0xD4) || decide (0xA2 ≤ r 0xCE)

/-- One slide step (`$B871`-`$B893`). -/
def flagStep (r : Ram) : Ram := fun i =>
  if i = 0x41C then r 0x41C - 1
  else if i = 0xD4 then r 0xD4 + 1 + (if r 0x41C ≠ 0 then 1 else 0)
  else if i = 0x10E then r 0x10E + 1
  else if i = 0x10D then r 0x10D - 1 - (if r 0x10E ≠ 0xFF then 1 else 0)
  else r i

/-- One pass of `DigitsMathRoutine`'s loop at `X = x`, `Y = y` (`dmDig`; the carry/borrow goes to `$133 + x`). -/
def dmPass (q : Ram) (x y : UInt8) : Ram :=
  let p := dmDig (q (0x134 + x.toUInt16)) (q (0x7D7 + y.toUInt16))
  fun i => if i = 0x7D7 + y.toUInt16 then p.1 else if i = 0x133 + x.toUInt16 then q i + p.2 else q i

/-- `DigitsMathRoutine` (`$8F5F`) with `Y = y`: the add loop (`X` = 5 down to 0) unless `OperMode` `$770` = 0,
then `$133`-`$139` := 0. -/
def digitsMath (q : Ram) (y : UInt8) : Ram :=
  let q' := if q 0x770 = 0 then q else
    dmPass (dmPass (dmPass (dmPass (dmPass (dmPass q 5 y) 4 (y - 1)) 3 (y - 2)) 2 (y - 3)) 1 (y - 4)) 0 (y - 5)
  fun i => if 0x133 ≤ i ∧ i ≤ 0x139 then 0 else q' i

/-- `GiveFPScr` (`$B899`) on RAM, up to `$0E` := 5 (the VRAM-buffer writes of `AddToScore` left out). -/
def flagScore (r : Ram) : Ram :=
  let y := r 0x10F
  let q := setR r (0x134 + (cart (0xB850 + y.toUInt16)).toUInt16) (cart (0xB84B + y.toUInt16))
  setR (digitsMath q (cart (0xBBFA + (r 0x753).toUInt16))) 0x0E 5

/-- **`FlagpoleRoutine` on RAM** (the graphics tail and the VRAM buffer left out). -/
def flagApply (r : Ram) : Ram :=
  let r8 := setR r 0x08 5
  if flagSliding r = true then (if flagDone r = true then flagScore r8 else flagStep r8) else r8

/-- The cells `flagApply` can change (one player: `$753` = 0). -/
def flagW : List UInt16 :=
  [0x08, 0x0E, 0xD4, 0x41C, 0x10D, 0x10E, 0x133, 0x134, 0x135, 0x136, 0x137, 0x138, 0x139,
   0x7DD, 0x7DE, 0x7DF, 0x7E0, 0x7E1, 0x7E2]

/-- **The path condition**: one player, and the score index in the tables' range on the score path. -/
def flagOk (r : Ram) : Bool :=
  r 0x753 == 0 && (!(flagSliding r && flagDone r) || decide (r 0x10F ≤ 4))

end Smb.Exec.Play
