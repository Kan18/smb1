import Smb.Level.Surface.ArcCells

/-! # Checks for `ArcHills` -/
namespace Smb.Level.Surface.Arcs
set_option maxRecDepth 100000
theorem edge_a : (edgeA.all fun z => hillOk z heightsA) = true := by native_decide
end Smb.Level.Surface.Arcs
