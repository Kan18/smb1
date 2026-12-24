import Smb.Level.Surface.StrikeHitKit

/-! # The frame behind the one in which he is hit, up to the enemies, on the way to the pole (see `StrikeHitKit`) -/
namespace Smb.Level.Surface.Strike
open Smb.Level.Play Smb.Level.Surface Open Bed

set_option maxRecDepth 100000 in
theorem soon_hits : soonK.half acheHint soonK.hits waiting justHit = true := by native_decide

end Smb.Level.Surface.Strike
