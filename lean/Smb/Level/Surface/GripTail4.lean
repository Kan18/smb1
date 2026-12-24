import Smb.Level.Surface.GripEnds

/-! # The second half of a frame of normal control in `last`, at any size: `$0E` = 4 at the enemies -/
namespace Smb.Level.Surface.Grip
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride

set_option maxRecDepth 100000 in
theorem grip_tail4 : TailOk 4 := ⟨tailHints ++ "track 79e\n" ++ slide, by native_decide⟩

end Smb.Level.Surface.Grip
