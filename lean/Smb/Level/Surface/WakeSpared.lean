import Smb.Level.Surface.WakeCalm

/-! # The enemies' half of the frame in which an injury ends: nothing hurts him (see `WakeCalm`) -/
namespace Smb.Level.Surface.Wake

set_option maxRecDepth 100000 in
theorem spared_ok : SparedOk := by unfold SparedOk; native_decide

end Smb.Level.Surface.Wake
