import Smb.Level.Surface.LateOwn
import Smb.Level.Surface.LateMid
import Smb.Level.Play.EndingCuts

/-!
# A defeated goomba does nothing to him while he is under control (`$0E` = 8)

The collision routine leaves at once when bit 5 of the state is set. But the drawing routine erases an enemy that is below the screen (`$B6+k` = 2), state
and all, in the middle of its turn. Then it is the vertical offscreen bits that keep the two apart: they are all set, so the box routine finds the enemy
off the screen. The analysis has to follow the bits for that, and is run for the page 2 and for the others in two halves.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def ctrlC : Cells := [(0x0E, .set [8])]
/-- The page of slot `k`'s height. -/
def Foe.high (k : Foe) : UInt16 := 0xB6 + k.val.toUInt16
/-- The offscreen bits are followed. -/
def bitsR : String := "\ntrack b6 b7\ntrack 3d1 3d2\ntrack 3d8 3d9\ntrack 0 7\nsplity f239 f26d\n"
def highs : Fin 3 → VS
  | 0 => .set [2]
  | 1 => .set (0 :: 1 :: ((List.range 125).map fun n => (n + 3).toUInt8))
  | 2 => .set ((List.range 128).map fun n => (n + 128).toUInt8)
def deadOk0 (b : Fin 3) : Bool :=
  stepOk (turnR [0] ++ bitsR) 0 0xAF05 0xAF08 0xF9 (bodyStack ++ looks ++ wholeOf 1) (ctrlC ++ [(Foe.high 0, highs b)] ++ deadC 0) [offC 0, deadC 0]
theorem ctrl_dead0 : ([0, 1, 2] : List (Fin 3)).all deadOk0 = true := by native_decide

end Smb.Level.Surface
