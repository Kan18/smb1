import Smb.Level.Surface.CastleSliding

/-! # The first half of a frame of the slide (see `CastleSliding`), with Down held for him (4) and with nothing held (0) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem last_slidStart : last.startOk slidWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_slidGate : last.gateOk frameHints slidWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_slidHead4 : last.tripOk slidHeadHints (some (0xAEF6, lastSlid)) none slidHead (headCutsD4 4) [gateBox (stSlid (pressed 4))] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_slidHead0 : last.tripOk slidHeadHints (some (0xAEF6, lastSlid)) none slidHead (headCutsD4 0) [gateBox (stSlid (pressed 0))] [] = true := by native_decide

end Smb.Level.Surface.Home
