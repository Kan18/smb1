import Smb.Level.Surface.CastleFloor
import Smb.Level.Surface.CastleGripStroll
import Smb.Level.Surface.MapHints

/-!
# A frame on the pole that keeps the map: cells, boxes and hints

As `CastleGripCells`, and besides his cells the frame keeps the loader's cells, `$73D`, the pole's columns and the way to the castle (`way`). It needs:

* No block bounces (`idle`): the block routine would write its tile back into the buffer.
* The loader is at `Loading`, so that `mapLoadJ` can take its place.
* In the second half the tiles of `way` are in every box. An enemy over a tile `$23` puts 0 there (`$E007`), and no tile of `way` is `$23`. The solver
  joins what a routine does not read, so `moreReads` puts `way` on every list of what is read; being constants the tiles make no new instances.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- No block bounces, and none is to be put back. -/
def idle : Cells := [(0x26, .set [0]), (0x27, .set [0]), (0x3EC, .set [0]), (0x3ED, .set [0])]
def wayHeld : List UInt16 := [0x3EC, 0x3ED, 0x73D] ++ loaderCells ++ way.map (·.1)
def wayHead : Follow := { held := gripHead.held ++ ([0x26, 0x27] ++ wayHeld) }
/-- The block routine puts `$26` and `$27` back as they are. -/
def wayTail : Follow := { held := gripCellsAt ++ wayHeld, loose := [(0x26, .set [0]), (0x27, .set [0])] }
def stWay : Cells := (0x0E, .set [5]) :: slotCells ++ [(0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] ++ idle ++ way
def lastWay : List Box :=
  [midBox (sorted ((0x0E, .set [5]) :: (0x26, .set [0]) :: (0x27, .set [0]) :: slotCells))
    (sorted ([(0x3EC, .set [0]), (0x3ED, .set [0]), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] ++ way))]

def headCutsW : List (Play.Kind × Cut × Follow) := [(.must, pauseCut last.G, wayHead), (.gate, timersCut, wayHead), (.must, holdCut, wayHead)]
def tailCutsW : List (Play.Kind × Cut × Follow) := [(.must, loadCutM, wayTail)]

def trackAll (l : Cells) : String := String.join (l.map fun d => "track " ++ hexOf d.1.toNat ++ "\n")
def wayHeadHints : String := gripHeadHints ++ trackAll (idle ++ way)
def moreReads (l : Cells) (text : String) : String :=
  let add := String.join (l.map fun d => " " ++ hexOf d.1.toNat)
  "\n" ++ String.join (((text.splitOn "\n").filter fun s => s.startsWith "reads ").map fun s => s ++ add ++ "\n")
/-- The buffer's columns 4 to 8 and 9 to 12 apart, at the reads and at the store. -/
def colHints : String := String.join (["e41f e431", "e3a8 e3ac", "dff5 e007", "e1b5 e1c7", "e40b e41e"].map fun s => "splitcb 6 " ++ s ++ " 4 9 d d0\n")
def wayTailHints : String :=
  let h := gripTailHints ++ "\n" ++ trackAll idle ++ Map.markHints ++ colHints ++ trackAll way
  h ++ moreReads way (last.text ++ h)

/-- The cells of the first half that are followed. -/
def wayWatch : List UInt16 := wayHead.held ++ slots
theorem way_within : ((wayHead.cells ++ stWay.map (·.1)).all wayWatch.contains) = true := by native_decide

end Smb.Level.Surface.Home
