import Smb.Level.Surface.LateMiss

namespace Smb.Level.Surface
/-- Slot 1, Mario's left edge from 129 on. -/
theorem miss1B : missOk 1 (missCases 1 129 57) = true := by native_decide
end Smb.Level.Surface
