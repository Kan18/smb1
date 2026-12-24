import Smb.Level.Surface.ArcCells

/-! # Checks for `ArcHills` -/
namespace Smb.Level.Surface.Arcs
set_option maxRecDepth 100000
theorem edge_b : ((List.range 5).all fun i => (edgeB i).all fun z => hillOk z [heightB i]) = true := by native_decide
end Smb.Level.Surface.Arcs
