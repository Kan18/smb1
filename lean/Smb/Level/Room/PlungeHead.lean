import Smb.Level.Room.PlungeArea

/-! # The first half of a frame while he falls into the bonus room -/
namespace Smb.Level.Room
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem plunge_gate : plunge.gateOk frameHints plungeWait.held = true := by native_decide
set_option maxRecDepth 100000 in
theorem plunge_head_ok : plunge.tripOk wideHeadHints (some (0xAEF6, lastPlunge)) none plungeWait (cuts2 plungeHead) [gateBox plungeState] [] = true := by
  native_decide

end Smb.Level.Room
