import Smb.Level.Surface.NapKit

/-! # `NapKit`: the fireballs -/
namespace Smb.Level.Surface.Naps
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem fires_up : fireOk [.walk, .flat] = true := by native_decide
theorem fires_none : fireOk [.dead, .off, .flag] = true := by native_decide
end Smb.Level.Surface.Naps
