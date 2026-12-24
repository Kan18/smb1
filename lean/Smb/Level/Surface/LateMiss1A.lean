import Smb.Level.Surface.LateMiss

namespace Smb.Level.Surface
/-- Slot 1, Mario's left edge from 1 on. -/
theorem miss1A : missOk 1 (missCases 1 1 128) = true := by native_decide
end Smb.Level.Surface
