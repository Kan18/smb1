import Smb.Level.Surface.StrikeBlow

/-! # A frame while he is hurt and moves, up to the enemies, right of the last block, on the way to the pole (see `StrikeKit`) -/
namespace Smb.Level.Surface.Strike
open Smb.Level.Play Smb.Level.Surface Open Bed

set_option maxRecDepth 100000 in
theorem far_moves : farK.half acheHint farK.moves poised (stSmart 0) = true := by native_decide

end Smb.Level.Surface.Strike
