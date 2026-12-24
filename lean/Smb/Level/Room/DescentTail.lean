import Smb.Level.Room.DescentChecks

/-!
# The way down the bonus pipe: the check of a frame's second half, the enemies and the level loader
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

/-- The coins that jump out of blocks (`$BB96`): their states are followed as relation 7, and each slot's state is treated value by
value until it has gone up (`$BB9E` to `$BBE8`), so that it is seen never to stay at `$30`. -/
def coinHints : String := "
forkrel bb96 7
forkterm bb9e 5
forkx bb9e 2a
forkterm bbe8 5
forkterm bbf4 5
psplit bb9e 8
psplit bbe8 8
psplit bbf4 8
"

theorem descent_tail : descent.tripOk (frameHints ++ coinHints) none none going (cuts2 goingTail) lastGoing [] = true := by native_decide

end Smb.Level.Room
