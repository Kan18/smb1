import Smb.Level.Surface.StrollHeld

/-! # His routine and the collision with the screen's left edge from `$B6B` to `$B7B`: the tables (see `StrollHeld`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem stays_held : last.casesOk holdHints 0xB0E9 0xB15A 0xF5 staysRanges staysHeld = true := by native_decide
set_option maxRecDepth 100000 in
theorem goes_held : last.casesOk holdHints 0xB0E9 0xB15A 0xF5 goesRanges goesHeld = true := by native_decide
set_option maxRecDepth 100000 in
theorem held_air_free : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 stayRanges heldAirFree = true := by native_decide
set_option maxRecDepth 100000 in
theorem held_block_free : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 footRanges heldBlockFree = true := by native_decide
set_option maxRecDepth 100000 in
theorem held_air_grip : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 poleAirRanges heldAirGrip = true := by native_decide
set_option maxRecDepth 100000 in
theorem held_block_grip : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 poleFeetRanges heldBlockGrip = true := by native_decide

end Smb.Level.Surface.Home
