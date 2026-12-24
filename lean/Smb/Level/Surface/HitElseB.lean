import Smb.Level.Surface.HitElseA
import Smb.Level.Surface.HitDead1

/-! # The same for slot 1, by the class of slot 0 -/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def elseLive1 (hints : String) (q : Cls) : Bool := stepOk hints 1 0xC8E0 0xC8FA 0xF7 (turnStack ++ looks ++ lookOf 0 ++ placeOf 0 ++ placeOf 1)
  (elseC ++ liveC 1 ++ q.cells 0) [offC 1 ++ q.cells 0, liveC 1 ++ q.cells 0, deadC 1 ++ q.cells 0]
theorem else_dead1 : Cls.all.all (dead1 elseC) = true := by native_decide
theorem else_live1 : [Cls.off, .flag, .dead].all (elseLive1 (turnR [0, 1] ++ meetR)) = true := by native_decide
theorem else_live1_live : elseLive1 (turnR [0, 1] ++ meetR ++ allR) .live = true := by native_decide

end Smb.Level.Surface.Hits
