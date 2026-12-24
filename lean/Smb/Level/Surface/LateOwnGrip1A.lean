import Smb.Level.Surface.LateOwn
import Smb.Level.Surface.LateMid

/-! # Slot 1 while he holds the pole, slot 0 live -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- Slot 1 defeated (its whole turn), or live (to behind the collision). -/
def gripDead1 (q : Cls) : Bool :=
  stepOk (turnR [0, 1] ++ meetR) 1 0xAF05 0xAF08 0xF9 (bodyStack ++ looks ++ lookOf 0 ++ placeOf 0) (gripC ++ deadC 1 ++ q.cells 0)
    [offC 1 ++ q.cells 0, deadC 1 ++ q.cells 0]
def gripLive1 (hints : String) (q : Cls) : Bool :=
  stepOk hints 1 0xC8E0 0xC8FA 0xF7 (turnStack ++ looks ++ lookOf 0 ++ placeOf 0 ++ placeOf 1) (gripC ++ liveC 1 ++ q.cells 0)
    [offC 1 ++ q.cells 0, liveC 1 ++ q.cells 0, deadC 1 ++ q.cells 0]
theorem grip_dead1_live : gripDead1 .live = true := by native_decide
theorem grip_live1_live : gripLive1 (turnR [0, 1] ++ meetR ++ allR) .live = true := by native_decide

end Smb.Level.Surface
