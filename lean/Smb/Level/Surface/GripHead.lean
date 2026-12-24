import Smb.Level.Surface.GripBand0
import Smb.Level.Surface.GripBand1
import Smb.Level.Surface.GripBand2
import Smb.Level.Surface.GripBand3

/-! # The first half of a frame of normal control in `last`, at any size, up to the pole -/
namespace Smb.Level.Surface.Grip
open Smb.Level.Play Smb.Level.Surface

theorem grip_head : last.tripOk headText (some (0xAEF6, ends)) none sightWait (cuts2 head) [gateBox st] [] = true :=
  head_ok fun i hi => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact grip_band0
    · exact grip_band1
    · exact grip_band2
    · exact grip_band3

end Smb.Level.Surface.Grip
