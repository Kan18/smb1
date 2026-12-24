import Smb.Level.Surface.LateOwnDead0

/-! # As `LateOwnDead0`, for slot 1, with slot 0 in one of its classes -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def deadOk1 (b : Fin 3) (q : Cls) : Bool :=
  stepOk (turnR [0, 1] ++ meetR ++ bitsR) 1 0xAF05 0xAF08 0xF9 (bodyStack ++ looks ++ lookOf 0 ++ placeOf 0) (ctrlC ++ [(Foe.high 1, highs b)] ++ deadC 1 ++ q.cells 0)
    [offC 1 ++ q.cells 0, deadC 1 ++ q.cells 0]
theorem ctrl_dead1_0 : Cls.all.all (deadOk1 0) = true := by native_decide

end Smb.Level.Surface
