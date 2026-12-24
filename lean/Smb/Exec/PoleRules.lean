import Smb.Exec.Play.Copies
import Smb.Exec.PoleBase

/-!
# `base` is what the collision does at the foot of the pole

`ruleOk`: on a RAM that holds the pole, its base block and the floor (`mapAt`) and his cells, the closed form `bgcApply` of the collision (the executable copy, see
`Smb.Sim.ExecEq`) moves and stops him as `base` says, and ends his rise as `risesOn` says. Where his sides find the pole, `base` does nothing.
-/
namespace Smb.Exec.PoleBase
open Smb.Model.Play Smb.Exec.Routine Smb.Exec.Play

/-- `Smb.Level.Surface.footing` and `poleMap`. -/
def mapped (a : UInt16) : Bool := a &&& 0xFF00 == 0x500 && 0x80 ≤ a &&& 0xFF && a &&& 0xFF < 0xD0 && 4 ≤ a &&& 0xF && a &&& 0xF ≤ 8
def mapAt (a : UInt16) : UInt8 := bif 0xB0 ≤ a &&& 0xFF then 0x54 else bif a &&& 0xF == 6 then (bif 0xA0 ≤ a &&& 0xFF then 0x61 else 0x25) else 0

/-- A RAM with nothing but the map and his cells: pixel `$C00 + x`, height `y`, speeds `v` and `vy`, `$45`, `$754`, `$714`; he is in the air. -/
def poleRam (x y v vy md size crouch : UInt8) : Ram := fun a =>
  if mapped a then mapAt a
  else if a = 0x86 then x else if a = 0x6D then 0x0C else if a = 0xCE then y else if a = 0xB5 then 1 else if a = 0x57 then v else if a = 0x9F then vy
  else if a = 0x45 then md else if a = 0x1D then 1 else if a = 0x754 then size else if a = 0x714 then crouch else if a = 0x0E then 8
  else if a = 0x74E then 1 else if a = 0x33 then 1 else 0

/-- His feet do not stop him, and his sides find the pole: he takes hold of it if he is near its middle, and else nothing happens. (`bgcApply` does not cover
this; the ROM's part for it is `Smb.Sim.SideClimb.window`.) -/
def holds (r : Ram) : Bool :=
  let q := bgcPre r
  let y := bgcY q
  let s := bgcSideRam q y
  let t := sideTile cart s (sideHitProbe cart s)
  !impeded cart q y && sideHitProbe cart s != 0 && t == 0x25

def placeOf (r : Ram) : Int := ((r 0x6D).toNat * 256 + (r 0x86).toNat : Nat)

def ruleOk (x y v vy md size crouch : UInt8) : Bool :=
  let r := poleRam x y v vy md size crouch
  let px : Int := ((0xC00 + x.toNat : Nat) : Int)
  let up := decide (0x80 ≤ vy)
  let o := base px (decide (0xA8 ≤ y)) (decide (y < 0xB0)) up v (dir v (md == 1))
  if holds r then y < 0xA8 && o == (0, false) && up == risesOn px up else
    let q := bgcApply r
    placeOf q == px + o.1 && q 0x57 == (if o.2 then 0 else v) &&
      (if y < 0xB0 then q 0xCE == y && q 0x1D == 1 && q 0x9F == (if up && !risesOn px true then 1 else vy)
       else q 0xCE == 0xB0 && q 0x1D == 0 && q 0x9F == 0)

/-- `$45` follows the speed. -/
def turned (v md : UInt8) : Bool := v == 0 || md == (if v < 128 then 1 else 2)

/-- Pixels 3136 to 3199, heights `$A5` to `$B4` (on the way up to `$AC`), each sign of the speeds, `$45` from 0 to 3; small if `size` = 1. -/
def rulesOk (size crouch : UInt8) : Bool :=
  (List.range 64).all fun x => (List.range 16).all fun y => ([0, 1, 0x28, 0xD8, 0xFF] : List UInt8).all fun v => ([0, 1, 4, 0xFB, 0xFF] : List UInt8).all fun vy =>
    ([0, 1, 2, 3] : List UInt8).all fun md =>
      !turned v md || (0x80 ≤ vy && 8 ≤ y) || ruleOk (0x40 + x.toUInt8) (0xA5 + y.toUInt8) v vy md size crouch

end Smb.Exec.PoleBase
