import Smb.Level.Surface.LaneKit

/-! # `LaneKit`: the fireballs, slot 0 empty or with the star flag -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem fires0 : [Cls.off, .flag].all (fun p => Cls.all.all (fireOk p)) = true := by native_decide

end Smb.Level.Surface.Lanes
