import Smb.Level.Surface.FairLists

/-! # The checks of the light stretches: the timers up to the call of the game, and the way from the collision to the enemies -/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem glide_ok : glideOk = true := by native_decide

theorem go_ok : goOk = true := by native_decide

theorem way_ok : wayOk = true := by native_decide

#print axioms glide_ok
#print axioms go_ok
#print axioms way_ok
end Smb.Level.Surface.Falling
