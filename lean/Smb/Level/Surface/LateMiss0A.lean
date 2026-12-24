import Smb.Level.Surface.LateMiss

namespace Smb.Level.Surface
/-- Slot 0, Mario's left edge from 1 on. -/
theorem miss0A : missOk 0 (missCases 0 1 128) = true := by native_decide
end Smb.Level.Surface
