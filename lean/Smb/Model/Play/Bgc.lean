import Smb.Model.Play.Ram
import Smb.Game
import Smb.Routine.FootCheckCall
import Smb.Routine.SideCheck

/-!
# `PlayerBGCollision` (`$DC64`) on its covered paths: `bgcApply`, `bgcOk`

The model of the routine called at `$B15A`, on the paths `Smb.Routine.PlayerBG`'s call theorems cover:
everything but the head coin, the head hit, a foot coin, the axe, the pipe-down entry, the jumpspring landing,
and at the side check a coin, a climbable tile or the side pipe entry (`bgcOk`; the rest is `Fns0.bgc`, opaque).

* Prologue (`bgcPre`): with `$716 = 0`, `$0E ∉ {$0B} ∪ [0, 4)`: `$1D := 1` if swimming (`$704 ≠ 0`), `2` if it was
  0 or 3; then, if `$B5 = 1`, `$490 := $FF`. The routine goes on only if also `$CE < $CF` (`bgcGo`).
* Box `y` (`bgcY`, `ChkCollSize`): 2 small or crouching, 1 big swimming, 0 big.
* Foot check (`footApply`, = `footCheck_ram` on the model cells by `Smb.Sim.Bgc.foot_*`): landing
  (`$CE &= $F0`, `$9F = $433 = $484 = $1D := 0`), a jumpspring hold (`$1D := 0`), the head bump (`$9F := 1`), or
  `ImpedePlayerMove` with side `$45` (`impeded`), after which the routine returns.
* Side check: on the foot check's RAM with `$EB` = the box's adder offset (`bgcSideRam`), at most one
  `ImpedePlayerMove` (`sideBlocks`, side `sideOf`).

All ROM reads are the cartridge's (`cart`, equal to `Smb.Sim.romB`).
-/

namespace Smb.Routine

/-- Ground under the feet, before `ChkFootMTile`'s jumpspring-animation test (`footSolid` without `$70E = 0`). -/
def footStop (prg ram : UInt16 → UInt8) (y : UInt8) : Bool :=
  let t := footTile prg ram y
  footProbed prg ram y && !climbable t && headSpeed prg ram y < 0x80 && t != 0xC5 && t != 0x5F && t != 0x60

/-- Ground under the feet while a jumpspring animates: `InitSteP` only. -/
def springHold (prg ram : UInt16 → UInt8) (y : UInt8) : Bool := footStop prg ram y && ram 0x70E != 0

/-- Landing on a jumpspring metatile (`ChkForLandJumpSpring`): excluded (`bgcRest`). -/
def springLand (prg ram : UInt16 → UInt8) (y : UInt8) : Bool :=
  lands prg ram y && (footTile prg ram y == 0x67 || footTile prg ram y == 0x68)

end Smb.Routine

namespace Smb.Model.Play
open Smb.Routine

/-- The cartridge's PRG as the routines read it. -/
def cart : UInt16 → UInt8 := fun a => Smb.prg.get! (a &&& 0x7FFF).toNat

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

/-- The `ImpedePlayerMove` of the run, if any, by its side (`$00`). -/
def bgcImpede (r : Ram) : Option UInt8 :=
  let q := bgcPre r
  let y := bgcY q
  bif !bgcGo r then none
  else bif impeded cart q y then some (q 0x45)
  else bif sideBlocks cart (bgcSideRam q y) then some (sideOf cart (bgcSideRam q y))
  else none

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

theorem bgcApply_keep (r : Ram) {i : UInt16} (h : bgcW.contains i = false) : bgcApply r i = r i := by
  simp only [bgcApply, h, cond_false]

end Smb.Model.Play
