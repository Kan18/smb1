import Smb.Level.Surface.LateMiss

namespace Smb.Level.Surface
/-- Slot 0, Mario's left edge from 129 on. -/
theorem miss0B : missOk 0 (missCases 0 129 57) = true := by native_decide
end Smb.Level.Surface
