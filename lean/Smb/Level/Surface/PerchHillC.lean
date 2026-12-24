import Smb.Level.Surface.PerchCells

/-! # A hurt Mario behind the stairs, above row 8, with his sides in two pages. A check for `PerchHills`. -/
namespace Smb.Level.Surface.Perched
open Smb.Level.Surface.Arcs
set_option maxRecDepth 100000
theorem edge_b : ((List.range 5).all fun i => (edgeB i).all fun z => hillOk z [heightB i]) = true := by native_decide
end Smb.Level.Surface.Perched
