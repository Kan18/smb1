import Smb.Exec.PoleRules

/-!
# The top of the flagpole's base block, and what the collision does to a height

`topRule`: on the map of `PoleRules`, at heights `$A0` to `$B4`, the closed form of the collision does one of three things to his height and vertical speed:
nothing; it ends his rise (`$9F` = 1, the fraction stays); or he lands (the height goes down to its row, the speed is 0, `$1D` = 0). And between `$A0` and `$A4`
he is not left falling over the block: he lands on it.
-/
namespace Smb.Exec.PoleBase
open Smb.Model.Play Smb.Exec.Routine Smb.Exec.Play

/-- `poleRam` with the fractions of his height and his vertical speed. -/
def fallRam (x y v vy md size crouch : UInt8) : Ram := fun a =>
  if a = 0x433 then 0x90 else if a = 0x416 then 0x48 else poleRam x y v vy md size crouch a

/-- Behind the head and the feet if his sides find the pole (`holds`; his height does not change after that), else behind the whole collision. -/
def afterFeet (r : Ram) : Ram := if holds r then footApply (bgcPre r) (bgcY (bgcPre r)) else bgcApply r

def topRule (x y v vy md size crouch : UInt8) : Bool :=
  let q := afterFeet (fallRam x y v vy md size crouch)
  q 0x416 == 0x48 && ((q 0xCE == y && q 0x1D == 1 && q 0x9F == vy && q 0x433 == 0x90) ||
      (0x80 ≤ vy && q 0xCE == y && q 0x1D == 1 && q 0x9F == 1 && q 0x433 == 0x90) ||
      (q 0xCE == y &&& 0xF0 && q 0x1D == 0 && q 0x9F == 0 && q 0x433 == 0)) &&
    (0xA5 ≤ y || q 0x1D == 0 || 0x80 ≤ q 0x9F || beside (placeOf q * 16))

/-- Pixels 3136 to 3199, heights `$A0` to `$B4` (on the way up to `$AC`), each sign of the speeds, `$45` from 0 to 3. -/
def topOk (size crouch : UInt8) : Bool :=
  (List.range 64).all fun x => (List.range 21).all fun y => ([0, 1, 0x28, 0xD8, 0xFF] : List UInt8).all fun v => ([0, 1, 4, 0xFB, 0xFF] : List UInt8).all fun vy =>
    ([0, 1, 2, 3] : List UInt8).all fun md =>
      !turned v md || (0x80 ≤ vy && 13 ≤ y) || topRule (0x40 + x.toUInt8) (0xA0 + y.toUInt8) v vy md size crouch

end Smb.Exec.PoleBase
