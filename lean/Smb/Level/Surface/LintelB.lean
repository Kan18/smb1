import Smb.Level.Surface.LintelKit

/-! # A check for `LintelRun` -/
namespace Smb.Level.Surface.Arcs
set_option maxRecDepth 100000
theorem lintel_b : lintelOk pixelsB = true := by native_decide
end Smb.Level.Surface.Arcs
