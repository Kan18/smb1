import Smb.Level.Surface.LateOwnTail

/-!
# The enemies' half of a frame while he goes into a pipe or falls into a hole (`$0E` = 3 or 6): slot 0, the sixth slot, the flag and the game timer

As on the pole (`LateOwnGrip0`): the enemies' collision with him asks for `$0E` = 8, the flagpole's routine for 4 or 5, the game timer for 8 or more.
-/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def pipeC : Cells := [(0x0E, .set [3, 6])]
def piped0 (q : Cls) (posts : List Cells) (pc e : UInt16) (s : UInt8) (kept : List UInt16) : Bool :=
  stepOk (turnR [0]) 0 pc e s (kept ++ looks ++ wholeOf 1) (pipeC ++ q.cells 0) posts
theorem pipe_dead0 : piped0 .dead [offC 0, deadC 0] 0xAF05 0xAF08 0xF9 bodyStack = true := by native_decide
theorem pipe_live0 : piped0 .live [offC 0, liveC 0, deadC 0] 0xC8E0 0xC8FA 0xF7 (turnStack ++ placeOf 0) = true := by native_decide
theorem pipe_six : stepOk (turnR [5]) 5 0xAF05 0xAF08 0xF9 (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 5) (pipeC ++ itemC 0x2E) [offC 5, itemC 0x2E] = true := by
  native_decide
theorem pipe_flag : pieceOk lightR 0xAF32 0xAF35 .top .top ownAll.held (bodyC ++ pipeC) bodyC = true := by native_decide
theorem pipe_timer : pieceOk lightR 0xAF35 0xAF38 .top .top ownAll.held (bodyC ++ pipeC) bodyC = true := by native_decide

end Smb.Level.Surface.Steer
