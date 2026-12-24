import Smb.Level.Surface.LaneKit

/-! # `LaneKit`: the fireballs, a goomba in slot 0 -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem fires1 : Cls.all.all (fireOk .live) = true := by native_decide
theorem fires2 : Cls.all.all (fireOk .dead) = true := by native_decide

end Smb.Level.Surface.Lanes
