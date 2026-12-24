import Smb.Level.Surface.LateMiss

namespace Smb.Level.Surface
/-- Slot 1, Mario's left edge from 186 on. -/
theorem miss1C : missOk 1 (missCases 1 186 57) = true := by native_decide
end Smb.Level.Surface
