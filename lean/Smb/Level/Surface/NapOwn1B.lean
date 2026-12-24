import Smb.Level.Surface.NapKit

/-! # `NapKit`: slot 1's own turn beside an empty slot or the star flag -/
namespace Smb.Level.Surface.Naps
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem own1_off : ownOk (ownR1 .off) 1 .off = true := by native_decide
theorem own1_flag : ownOk (ownR1 .flag) 1 .flag = true := by native_decide
end Smb.Level.Surface.Naps
