import Smb.Level.Surface.LateMiss

namespace Smb.Level.Surface
/-- Slot 0, Mario's left edge from 186 on. -/
theorem miss0C : missOk 0 (missCases 0 186 57) = true := by native_decide
end Smb.Level.Surface
