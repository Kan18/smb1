import Smb.Level.Surface.VoidWayHints

/-! # The first half while he is hurt, in `soonV`: he does not move -/
namespace Smb.Level.Surface.Void
open Smb.Sum Smb.Level.Play Bed

set_option maxRecDepth 100000 in
theorem soon_lies : (Ways.lain.all fun d => soonK.half acheHints soonK.lies waiting (stLull d)) = true := by native_decide
set_option maxRecDepth 100000 in
theorem soon_sizes : soonK.half acheHints soonK.sizes poised (stSmart 1) = true := by native_decide

end Smb.Level.Surface.Void
