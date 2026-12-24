import Smb.Level.Surface.StrikeBlow

/-! # A frame of normal control up to the enemies, near the pole (see `StrikeKit`) -/
namespace Smb.Level.Surface.Strike
open Smb.Level.Play Smb.Level.Surface Open Bed

set_option maxRecDepth 100000 in
theorem last_plays : lastK.half headHint lastK.plays poised st8 = true := by native_decide

end Smb.Level.Surface.Strike
