import Smb.Level.Surface.StrollCuts

/-! # The checks of a frame of the walk to the castle at any height (see `StrollCuts`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem last_auto : last.autoOk frameHints = true := by native_decide
theorem last_side : last.puts [(0x490, .top)] = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_strollStart : last.startOk strollWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_strollGate : last.gateOk frameHints strollWatch = true := by native_decide
theorem last_strollKeeps : last.loadKeeps strollTail.held = true := by native_decide
theorem stroll_within : ((strollHead.cells ++ stStroll.map (·.1)).all strollWatch.contains) = true := by native_decide

end Smb.Level.Surface.Home
