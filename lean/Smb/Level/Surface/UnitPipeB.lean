import Smb.Level.Surface.LateOwnGrip1A

/-! # The enemies' half while he goes into a pipe or falls into a hole: slot 1 -/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- Slot 1 defeated (its whole turn), or live (to behind the collision). -/
def pipeDead1 (q : Cls) : Bool :=
  stepOk (turnR [0, 1] ++ meetR) 1 0xAF05 0xAF08 0xF9 (bodyStack ++ looks ++ lookOf 0 ++ placeOf 0) ([(0x0E, .set [3, 6])] ++ deadC 1 ++ q.cells 0)
    [offC 1 ++ q.cells 0, deadC 1 ++ q.cells 0]
def pipeLive1 (hints : String) (q : Cls) : Bool :=
  stepOk hints 1 0xC8E0 0xC8FA 0xF7 (turnStack ++ looks ++ lookOf 0 ++ placeOf 0 ++ placeOf 1) ([(0x0E, .set [3, 6])] ++ liveC 1 ++ q.cells 0)
    [offC 1 ++ q.cells 0, liveC 1 ++ q.cells 0, deadC 1 ++ q.cells 0]
theorem pipe_dead1 : [Cls.off, .flag, .dead, .live].all pipeDead1 = true := by native_decide

end Smb.Level.Surface.Steer
