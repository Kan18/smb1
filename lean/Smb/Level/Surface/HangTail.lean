import Smb.Level.Surface.StrollClear
import Smb.Level.Surface.StandTail

/-! # The second half of the frame of a grab, at any height: rows 0 to 7 of the columns 196 to 204 stay (the check) -/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play
/-- On the pole at the enemies, at any height. -/
def hangFoes : Cells := sorted ([(0x0E, .set [4]), (0x1D, .set [3]), (0xCE, .set (spread 0x08 0xA5)), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] ++ slotCells ++ idle ++ clearSky ++ Surface.bodyC)
def hangBox : Box := { extEntry 0xAEF6 0xF9 with cells := hangFoes }
def skyTail : Follow := { held := skyAt ++ (0x73D :: 0x86 :: loaderCells) }
def skyHints : String :=
  let h := gripTailHints ++ "\ntrack 14\ntrack 1b\ntrack 1d\ntrack ce\n" ++ trackAll idle ++ Map.markHints ++ colHints ++ trackAll clearSky
  h ++ moreReads clearSky (last.text ++ h)
set_option maxRecDepth 100000 in
theorem sky_tail : last.tripOk skyHints none none skyTail [(.must, loadCutM, skyTail)] [hangBox] [] = true := by native_decide
end Smb.Level.Surface.Home
