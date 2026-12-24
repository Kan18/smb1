import Smb.Level.Surface.Last

/-! # The check of the second half of a frame before the end of the slide (see `Last`) -/
namespace Smb.Level.Surface
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem last_roamTail : last.tripOk (tailHints ++ slide) none none roamTail (cuts2 roamEnd) lastRoam [] = true := by native_decide

end Smb.Level.Surface
