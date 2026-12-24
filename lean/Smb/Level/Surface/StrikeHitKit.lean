import Smb.Level.Surface.StrikeBlow

/-!
# The frame behind the one in which he is hit

`$0E` = `$A` and `$747` = `$FF`. As `Kit.lies`, but `$747` is followed to the enemies, where it is `$FE`: so behind the frame it is not `$FF`, and nothing but a number writes to the picture buffer (`Loud`).
-/
namespace Smb.Level.Surface.Strike
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def asleep : Follow := { held := [0x747, 0x0E, 0x70B] }
def Kit.hits {A : Area} (K : Kit A) : List (Station A) := [(.must, pauseJoint A K.lim, more waiting), (.gate, tickJoint A K.lim K.tock, more asleep)]
def justHit : Cells := stLull (0xA, 0xFF, 0xFF)

end Smb.Level.Surface.Strike
