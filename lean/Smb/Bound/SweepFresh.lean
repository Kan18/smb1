import Smb.Bound.SweepPose

/-!
# Explicitly empty initial pipe-cap footprint

The early area file used by the existing movement proof is intentionally
more permissive than a location proof requires. Add the two relevant tile
IDs on top of that existing admission rather than editing its old tables.
Use both scratch metatile copies as well as all 416 live cells.
-/
namespace Smb.Bound.Sweep

def unoccupied (s : Node) (i : UInt16) :=
  excludes s.g i 0x10 && excludes s.g i 0x11

def cleanCaps (s : Node) :=
  (List.range 0x1A0).all (fun i => unoccupied s (0x500 + i.toUInt16)) &&
    unoccupied s 0x3E8 && unoccupied s 0x3E9

/-- No sideways pipe end either, in the same cells. -/
def cleanSides (s : Node) :=
  (List.range 0x1A0).all (fun i => excludes s.g (0x500 + i.toUInt16) 0x1F) && excludes s.g 0x3E8 0x1F && excludes s.g 0x3E9 0x1F

/-- No other entrance is chosen, the player who is not on has no halfway page and no area, the timers are not halted, and the
game timer has been set. -/
def plainLayout : Smb.Bound.Sweep.Layout := [(0x752,0), (0x762,0), (0x767,0), (0x747,0), (0x757,0), (0x75B,0)]

def handed (s : Node) := enters s && cleanCaps s && (cleanSides s && exactly s plainLayout)

end Smb.Bound.Sweep
