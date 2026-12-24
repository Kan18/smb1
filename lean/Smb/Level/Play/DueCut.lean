import Smb.Level.Play.Checks

/-!
# The loader's cut and the enemies' starting boxes, with `$773` = 0

A frame gets to the loader (`$AF6F`) with `$773` = 0, unless something in it has called for a buffer of its own. `loadCut` and `lastBack` allow 6 as well, and so
they cannot say that the loader is not left waiting. `loadCut0` and `lastBack0` ask for 0.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- `loadCut`, which the frame must reach with `$773` = 0. -/
def loadCut0 (g : Global) (q : Proc) : Cut := { loadCut g q with pre := fun b => (loadCut g q).pre b && (known g b 0x773).sub (.set [0]) }

def clean (b : Box) : Box := { b with cells := b.cells.filter (·.1 != 0x773) ++ [(0x773, .set [0])] }
def lastBack0 (ds : List UInt8) : List Box := (lastBack ds).map clean

section
variable {A : Area} {s0 top : Nat} (k : A.Kit s0 top)
/-- The cuts of a tail in normal control, with `loadCut0`. -/
def Area.Kit.cutsBack0 : List (Kind × Cut × Follow) :=
  [(.opt, (hitJoint A k.lim [9, 0xA, 0xB, 0xC] k.hitL).cut, foes [0x70B] small), (.opt, (hitJoint A k.lim [0xB] k.hitB).cut, foes [0x70B] small),
    (.must, loadCut0 A.G A.ext[0]!, foes [0x70B] small)]
end
end Smb.Level.Play
