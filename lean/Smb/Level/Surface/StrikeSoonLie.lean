import Smb.Level.Surface.StrikeBlow

/-! # A frame while he is hurt and lies, up to the enemies, on the way to the pole (see `StrikeKit`) -/
namespace Smb.Level.Surface.Strike
open Smb.Level.Play Smb.Level.Surface Open Bed

set_option maxRecDepth 100000 in
theorem soon_lies : (Void.Ways.lain.all fun d => soonK.half acheHint soonK.lies waiting (stLull d)) = true := by native_decide
set_option maxRecDepth 100000 in
theorem soon_gate : soonK.gate nearHints = true := by native_decide

end Smb.Level.Surface.Strike
