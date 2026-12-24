import Smb.Level.Surface.HaltKit

/-! # The second half of a frame in `last`, for a small Mario on the pole -/
namespace Smb.Level.Surface.Halt
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride

set_option maxRecDepth 100000 in
theorem halt_tail4 : tailOk 4 := ⟨tailHints ++ slide, by native_decide⟩

end Smb.Level.Surface.Halt
