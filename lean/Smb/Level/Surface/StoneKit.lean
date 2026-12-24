import Smb.Level.Surface.VoidWayHints
import Smb.Level.Surface.VoidTail
import Smb.Level.Surface.StrollStairs
import Smb.Level.Surface.TendStep

/-!
# The stairs' stones stay, whatever he does: the cuts

The cells `stairsAt` (rows 8 to 10 of the columns 182 to 191) and the loader's own are held from the start of a frame to the enemies, in the areas of `VoidWay` (`soonV`, `lastV`), and from there up to the loader's turn in
`void`: a solid tile is never struck, and no tile is put back there. So only the loader changes them: that is `StoneCalls`.
-/
namespace Smb.Level.Surface.Stone
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Void
open Home (stairsAt loaderCells)

/-- What is held besides. -/
def more : List UInt16 := stairsAt ++ loaderCells
def with_ (m : Follow) : Follow := { m with held := more ++ m.held }
/-- The cells known at the start. -/
def firsts : List UInt16 := Void.firsts ++ more
def startOk (A : Area) : Bool := A.startOk firsts
def half (A : Area) (h : String) (js : List (Station A)) (m : Follow) (st : Cells) : Bool :=
  A.tripOk h (some (0xAEF6, lastRoam)) none (with_ m) (cuts2 (js.map fun j => (j.1, j.2.1, with_ j.2.2))) [gateBox st] []
/-- The loader's turn; what is known behind it is in the area's memory condition. -/
def turnCut : Cut where
  pc := 0xAF6F
  pre b := b.s == 0xF9 && b.p.sub (.set flags) && low b && (known void.G b 0x340).sub (.set [0])
  after b := [pastBox b 0xAF92 Tend.callRanges none2, pastBox b 0xAF92 Tend.callRanges next6]
def tailOk (h : String) : Bool := void.tripOk h none none (with_ Void.way) [(.must, turnCut, with_ Void.way)] lastRoam []

end Smb.Level.Surface.Stone
