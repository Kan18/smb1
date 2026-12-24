import Smb.Level.Surface.NapKit

/-! # `NapKit`: the end of the frame -/
namespace Smb.Level.Surface.Naps
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem tails : ends.all tailOk = true := by native_decide
end Smb.Level.Surface.Naps
