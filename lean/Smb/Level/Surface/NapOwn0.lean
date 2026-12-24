import Smb.Level.Surface.NapKit

/-! # `NapKit`: slot 0's own turn -/
namespace Smb.Level.Surface.Naps
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem own0 : ownOk ownR0 0 .off = true := by native_decide
end Smb.Level.Surface.Naps
