import Smb.Level.Play.SightEnd
import Smb.Level.Surface.WalkKit
import Smb.Level.Surface.NearKit

/-! # He is drawn, or passed over in an odd frame: the tables of `drawJoint` for `walk` and `near` -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_sightDraw : walk.DrawOk := ⟨by native_decide, by native_decide⟩
theorem near_sightDraw : near.DrawOk := ⟨by native_decide, by native_decide⟩

end Smb.Level.Surface
