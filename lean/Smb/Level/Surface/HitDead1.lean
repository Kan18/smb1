import Smb.Level.Surface.HitWays
import Smb.Level.Surface.LateOwnDead0

/-!
# Slot 1 when he is out of control, slot 0 not live
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def dead1 (l : Cells) (q : Cls) : Bool := stepOk (turnR [0, 1] ++ meetR ++ bitsR) 1 0xAF05 0xAF08 0xF9 (bodyStack ++ looks ++ lookOf 0 ++ placeOf 0)
  (l ++ deadC 1 ++ q.cells 0) [offC 1 ++ q.cells 0, deadC 1 ++ q.cells 0]
def outLive1 (hints : String) (q : Cls) : Bool := stepOk hints 1 0xC8E0 0xC8FA 0xF7 (turnStack ++ looks ++ lookOf 0 ++ placeOf 0 ++ placeOf 1)
  (outC ++ liveC 1 ++ q.cells 0) [offC 1 ++ q.cells 0, liveC 1 ++ q.cells 0, deadC 1 ++ q.cells 0]
theorem out_dead1 : [Cls.off, .flag, .dead].all (dead1 outC) = true := by native_decide
theorem out_live1 : [Cls.off, .flag, .dead].all (outLive1 (turnR [0, 1] ++ meetR)) = true := by native_decide

end Smb.Level.Surface.Hits
