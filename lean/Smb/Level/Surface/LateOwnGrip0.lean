import Smb.Level.Surface.LateOwn
import Smb.Level.Surface.LateMid

/-! # Slot 0 while he holds the pole: the enemies' collision with him asks for `$0E` = 8, so nothing of his changes -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def gripped0 (q : Cls) (posts : List Cells) (pc e : UInt16) (s : UInt8) (kept : List UInt16) : Bool :=
  stepOk (turnR [0]) 0 pc e s (kept ++ looks ++ wholeOf 1) (gripC ++ q.cells 0) posts
theorem grip_dead0 : gripped0 .dead [offC 0, deadC 0] 0xAF05 0xAF08 0xF9 bodyStack = true := by native_decide
theorem grip_live0 : gripped0 .live [offC 0, liveC 0, deadC 0] 0xC8E0 0xC8FA 0xF7 (turnStack ++ placeOf 0) = true := by native_decide
/-- A power-up in the sixth slot does nothing to him either. -/
theorem grip_six : stepOk (turnR [5]) 5 0xAF05 0xAF08 0xF9 (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 5) (gripC ++ itemC 0x2E) [offC 5, itemC 0x2E] = true := by
  native_decide

end Smb.Level.Surface
