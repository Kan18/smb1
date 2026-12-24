import Smb.Level.Surface.LagOpenCells

/-! # Checks for `LagOpen` -/
namespace Smb.Level.Surface.Arcs
set_option maxRecDepth 100000
theorem floor_all : ((openFlat lowRows ++ openEdge lowRows).all fun z => floorOk z) = true := by native_decide
end Smb.Level.Surface.Arcs
