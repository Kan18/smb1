import Smb.Level.Surface.OpenArea
import Smb.Level.Surface.OpenKit
import Smb.Level.Surface.BedCellsKits
import Smb.Level.Play.Lull

/-!
# Areas for the frames in which he is frozen

The sheets of `Opened` on top of `dryWalk` and `dryNear`, so that one frame keeps all that is carried of the map, and the state of play (`walk`, `near`) as well.

* `lullWalk`: up to call 32; no tile of the pole is there.
* `lullSoon`, `lullLast`: as `openSoon`, `openLast`, but he does not touch the pole.
-/
namespace Smb.Level.Surface.Rest
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Open Stride

/-- The sheet of `openSoon` without the pole. -/
def bareSheet : Sheet := ⟨Map.own, lower Bed.plain ++ ((upper [0]).map fun d => (d.1, d.2.filter fun v => v != 0x24 && v != 0x25)) ++ blocks, lateFloors ++ lowRows Bed.plain bareCols, 0, 32⟩
def lullWalk : Area := .ofText (bareSheet.text (Due.dryText walkText))
def soonBase : Area := .ofText (noEnd (Open.soonSheet.text (Due.dryText nearText)))
def lastBase : Area := .ofText (noEnd (Open.lastSheet.text (Due.dryText nearText)))
def lullSoon : Area := entriesFor soonBase [Map.part1, Map.part2]
def lullLast : Area := entriesFor lastBase [tail1, tail2]

end Smb.Level.Surface.Rest
