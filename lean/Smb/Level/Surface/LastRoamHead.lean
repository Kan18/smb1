import Smb.Level.Surface.Last

/-! # The check of the first half of a frame before the end of the slide (see `Last`) -/
namespace Smb.Level.Surface
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem last_roamHead : last.tripOk (lastHints ++ pole) (some (0xAEF6, lastRoam)) none roam (cuts2 roamHead) [gateBox stRoam] [] = true := by native_decide

end Smb.Level.Surface
