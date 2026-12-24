import Smb.Level.Surface.PerchCells

/-! # A hurt Mario high up over the stairs. Checks for `PerchHills`. -/
namespace Smb.Level.Surface.Perched
open Smb.Level.Surface.Arcs
set_option maxRecDepth 100000
theorem flat_a : (flatA.all fun z => hillOk z heightsA) = true := by native_decide
theorem edge_a : (edgeA.all fun z => hillOk z heightsA) = true := by native_decide
end Smb.Level.Surface.Perched
