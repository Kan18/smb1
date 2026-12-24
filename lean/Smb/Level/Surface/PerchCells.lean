import Smb.Level.Surface.RiseRun
import Smb.Level.Surface.ArcCells
import Smb.Level.Play.Shrink

/-!
# A hurt Mario's collision near the floor and over the stairs: what is checked

`SoleRun`, `RiseRun` and `ArcHills` say what the tiles near him do, for `$0E` = 8, in the area `late`. Here the same for `$0E` = `$A`, whether his size changes or not, in the area `passing`, where the rest of his
frame is known (`Play/Shrink`, `Play/Ache`). The check is cut at `$DCF6` (his feet) and `$DD5E` (his sides):

* `$B15A` to `$DCF6`: the call and his head. `sinks`: his feet are in the floor by 4 pixels at most and he does not rise; `rises`: he rises at `$CE` = `$A2` to `$AF`; `waits`: he has the speed of a jump at `$CE` = `$B0`.
* `$DCF6` to `$DD5E`: `lands`, he lands on the floor.
* `$DCF6` or `$DD5E` to `$B15D`: `TouchFeet`, `TouchSide` (`Play`), on any map.
* Over the stairs, and above the screen, there is nothing: `PerchHills`, `sky_ok`.

`allHs` are hints: what the solver keeps apart.
-/
namespace Smb.Level.Surface.Perched
open Smb Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Play.Shrink Smb.Level.Surface
open Smb.Level.Surface.Falling (soles soles24 brows headRows headRows78 restRows soft caught tracks probes)

/-! ## The level's floor, as `Falling.spots` and `Falling.crowns` have it -/

/-- Half pages of the block buffer: his page is odd, or even; and where he is in it. -/
def oddV : VS := bytes (· &&& 1 == 1)
def evenV : VS := bytes (· &&& 1 == 0)
def at_ (g : VS) (p : UInt8 → Bool) : Cells := [(0x6D, g), (0x86, bytes p)]
/-- The floor that is known, and where he is: all of row 11, or all but the columns 184 to 191. -/
def floors : Array (List UInt16 × Cells) := #[(soles, []), (soles24, at_ oddV (· < 0x74)), (soles24, at_ evenV (· < 0x80)), (soles24, at_ evenV fun u => 0x80 ≤ u && u < 0xF4),
  (soles24, at_ evenV fun u => 0xF4 ≤ u && u < 0xFD), (soles24, at_ evenV (0xFD ≤ ·))]
def floorC (k : Fin 6) : Cells := (floors[k.val]).1.map (fun a => (a, .set [0x54])) ++ (floors[k.val]).2
/-- The rows of his head without soft tiles, and where he is: all of rows 8 to 10, or all but the columns of the castle. -/
def roofs : Array (List UInt16 × Cells) := #[(headRows, []), (headRows78, at_ oddV (· < 0x80)), (headRows78, at_ oddV fun u => 0x80 ≤ u && u < 0xF8), (headRows78, at_ oddV (0xF8 ≤ ·)),
  (headRows78, at_ evenV (· < 0x80)), (headRows78, at_ evenV fun u => 0x80 ≤ u && u < 0x98)]
/-- The area's tiles, those with `p`. -/
def tileV (p : UInt8 → Bool) (a : UInt16) : VS := bytes fun u => (gAt passing.G a).mem u && p u
def roofC (k : Fin 6) : Cells := restRows.map (fun a => (a, tileV (fun u => !(caught u || ((roofs[k.val]).1.contains a && soft u))) a)) ++ (roofs[k.val]).2
/-- No coin at his head, which would end the collision. -/
def browC : Cells := brows.map fun a => (a, tileV (fun u => u != 0xC2 && u != 0xC3) a)

/-! ## Him -/

def onC : Cells := [(0x0E, .set [0xA]), (0xB5, .set [1])] ++ homeC
/-- His height, his speed upwards and `$1D`. -/
def airC (y v : VS) (s : List UInt8) : Cells := [(0xCE, y), (0x9F, v), (0x1D, .set s)]
def sunkY : VS := .set [0xB0, 0xB1, 0xB2, 0xB3, 0xB4]
def downV : VS := bytes (· < 0x80)
def lowY : VS := bytes fun u => 0xA2 ≤ u && u < 0xB0
/-- On his way up, and not as from a brick. -/
def upV : VS := bytes fun u => 0x80 ≤ u && u != 0xFE
def leapV : VS := .set [0xFB, 0xFC]
/-- Which part of him is looked at, and where the collision's routine returns to. -/
def feetC : Cells := [(0xEB, .set [0, 7, 0xE]), (0x1F6, .set [0x5C]), (0x1F7, .set [0xB1])]
def landedC : Cells := [(0xCE, .set [0xB0]), (0x9F, .set [0]), (0x1D, .set [0]), (0x433, .set [0])]

/-- What the end of the frame asks for. -/
def quiet : List UInt16 := [0x747, 0x70B, 0x746, 0x7F8]
def headM : Follow := { held := quiet ++ [0x6D, 0x86] ++ restRows }
def landM : Follow := { held := quiet }

/-! ## The checks -/

def allHs (l : List UInt16) : String := frameHints ++ tracks ([0, 1, 2, 3, 4, 5, 6, 7, 0xEB, 0xCE, 0xB5, 0x754, 0x714, 0xE, 0x1D, 0x86, 0x6D, 0x704, 0x9F, 0x433] ++ l) ++ probes ["dc64", "e3e9", "e3e8", "e3ec", "e3f0"] ++
  "splita dc64 de00\nsplitcr 0 dc64 de00\nsplitcr 1 dc64 de00\nsplitcr 3 e41f e431\nsplitcr 6 e3f0 e41e\nsplitcr 2 e3f0 e41e\nsplita e41e e431\npsplita 9be1\nreads 9be1 0-7ff\n"
def pieceOk (hints : String) (m : Follow) (pc pc' : UInt16) (s s' : UInt8) (l : Cells) (ls : List Cells) : Bool :=
  passing.tripOk hints (some (pc', ls.map (Shrink.box pc' s'))) none m [] [Shrink.box pc s l] []

def sinkIn (k : Fin 6) : Cells := floorC k ++ browC ++ airC sunkY downV [0, 1, 2] ++ onC
def sinkOut : List Cells := [airC sunkY downV [0, 1, 2] ++ feetC ++ onC]
def riseIn (k : Fin 6) : Cells := roofC k ++ airC lowY upV [0, 1, 2] ++ onC
/-- As before, or the ceiling. -/
def riseOut : List Cells := [airC lowY upV [0, 1, 2] ++ feetC ++ onC, airC lowY (.set [1]) [0, 1, 2] ++ feetC ++ onC]
def waitIn (k : Fin 6) : Cells := roofC k ++ airC (.set [0xB0]) leapV [1] ++ onC
def waitOut : List Cells := [airC (.set [0xB0]) leapV [1] ++ feetC ++ onC, airC (.set [0xB0]) (.set [1]) [1] ++ feetC ++ onC]
def landIn (k : Fin 6) : Cells := floorC k ++ airC sunkY downV [0, 1, 2] ++ feetC ++ onC
def landOut : List Cells := [landedC ++ feetC ++ onC]

theorem sinks : ∀ k, pieceOk (allHs (soles ++ brows)) headM 0xB15A 0xDCF6 0xF7 0xF5 (sinkIn k) sinkOut = true := by native_decide
theorem rises : ∀ k, pieceOk (allHs restRows) headM 0xB15A 0xDCF6 0xF7 0xF5 (riseIn k) riseOut = true := by native_decide
theorem waits : ∀ k, pieceOk (allHs restRows) headM 0xB15A 0xDCF6 0xF7 0xF5 (waitIn k) waitOut = true := by native_decide
theorem lands : ∀ k, pieceOk (allHs soles) landM 0xDCF6 0xDD5E 0xF5 0xF5 (landIn k) landOut = true := by native_decide
theorem outs_plain : (sinkOut ++ riseOut ++ waitOut ++ landOut).all plainly = true := by native_decide

/-! ## Over the stairs and above the screen -/

open Smb.Level.Surface.Arcs (Zone hillR thinW hillW heightsA heightB flatA edgeA wallB flatB edgeB)
/-- `Arcs.hillPre` for him. -/
def hillPre (z : Zone) (y : VS) : Cells := sorted (z.place ++ z.map ++ [(0x0E, .set [0xA]), (0xB5, .set [1]), (0x1D, .set [0, 1, 2]), (0xCE, y), (0x704, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4])])
def hillOk (z : Zone) (ys : List VS) : Bool := passing.casesOk (hillR z) 0xB15A 0xB15D 0xF7 thinW (ys.map fun y => (hillPre z y, [(0x1D, .set [1, 2])]))
def wallOk (z : Zone) (ys : List VS) : Bool :=
  passing.casesOk (hillR z) 0xB15A 0xB15D 0xF7 hillW (ys.map fun y => (hillPre z y, [(0x1D, .set [1, 2]), (0x6D, .set [0x0B]), (0x86, .set [0xDD, 0xDE])]))

def skyIn : Cells := [(0x0E, .set [0xA]), (0xB5, .set [0]), (0x1D, .set [0, 1, 2])]
theorem sky_ok : passing.casesOk (allHs []) 0xB15A 0xB15D 0xF7 thinW [(skyIn, [(0x1D, .set [1, 2])])] = true := by native_decide

end Smb.Level.Surface.Perched
