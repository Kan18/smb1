import Smb.Level.Room.CalmArea

/-! # The checks of his movement and of the background collision, for `tidy`: what `moved_collided` asks of an area -/
namespace Smb.Level.Room
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem tidy_move : tidy.moveOk frameHints = true := by native_decide
set_option maxRecDepth 100000 in
theorem tidy_collide : tidy.collideOk tidyHints hitRanges = true := by native_decide

end Smb.Level.Room
