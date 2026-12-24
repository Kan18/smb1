import Smb.Level.Surface.NapKit

/-! # `NapKit`: slot 1's own turn beside a goomba -/
namespace Smb.Level.Surface.Naps
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem own1_walk : ownOk (ownR1 .walk) 1 .walk = true := by native_decide
theorem own1_dead : ownOk (ownR1 .dead) 1 .dead = true := by native_decide
end Smb.Level.Surface.Naps
