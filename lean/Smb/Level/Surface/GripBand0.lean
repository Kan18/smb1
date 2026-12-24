import Smb.Level.Surface.GripBands

/-! # The first half of a frame of normal control in `last`, at any size, behind his movement: band 0 of his place -/
namespace Smb.Level.Surface.Grip

set_option maxRecDepth 100000 in
theorem grip_band0 : BandOk 0 := by native_decide

end Smb.Level.Surface.Grip
