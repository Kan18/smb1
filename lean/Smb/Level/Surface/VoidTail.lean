import Smb.Level.Surface.VoidKit
import Smb.Level.Surface.MapHints
import Smb.Level.Surface.BedHeights

/-! # The check of the second half of a frame in `void` (see `VoidFrame`) -/
namespace Smb.Level.Surface.Void
open Smb.Sum Smb.Level.Play Bed


def tailHint : String := tailHints ++ slide ++ Map.markHints ++ columnHints ++ slotHints
set_option maxRecDepth 100000 in
theorem void_tail : tailOk tailHint = true := by native_decide

end Smb.Level.Surface.Void
