import Smb.Level.Surface.LagOpenCells

/-! # Checks for `LagOpen` -/
namespace Smb.Level.Surface.Arcs
set_option maxRecDepth 100000
theorem open_flat : ([5, 6, 7].all fun i => (openFlat (rowsB i)).all fun z => hillOk z [heightB i]) = true := by native_decide
end Smb.Level.Surface.Arcs
