import Smb.Level.Surface.Last

/-!
# A frame on the pole with `$0E = 5`: the cells that are followed, and the second half's check

Apart from the tables of his routine, so that these can change without the long check of the second half (`CastleGripTail`).
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- What only his routine changes. -/
def gripCellsAt : List UInt16 := [0x0E, 0x1D, 0x33, 0x45, 0x57, 0x6D, 0x86, 0xB5, 0xCE, 0x400, 0x490, 0x700, 0x703, 0x705, 0x70B, 0x714, 0x71A, 0x71B,
  0x71C, 0x71D, 0x723, 0x746, 0x747, 0x74E, 0x754, 0x759, 0x783, 0x789]
def gripTail : Follow := { held := gripCellsAt }
def stGrip : Cells := (0x0E, .set [5]) :: slotCells ++ [(0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])]
def lastGrip : List Box := [midBox ((0x0E, .set [5]) :: slotCells) [(0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])]]

def tailCutsG : List (Play.Kind × Cut × Follow) := [(.must, loadCut last.G last.ext[0]!, gripTail)]
def gripTailHints : String := tailHints ++ "\ntrack e\ntrack 746\ntrack 747\ntrack 6fc\ntrack 70b\n" ++ stroll ++ slide

end Smb.Level.Surface.Home
