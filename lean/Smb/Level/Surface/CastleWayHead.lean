import Smb.Level.Surface.CastleWay

/-! # The first half of a frame on the pole that keeps the map (see `CastleWay`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem last_wayStart : last.startOk wayWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_wayGate : last.gateOk frameHints wayWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_wayHead : last.tripOk wayHeadHints (some (0xAEF6, lastWay)) none wayHead headCutsW [gateBox stWay] [] = true := by native_decide

end Smb.Level.Surface.Home
