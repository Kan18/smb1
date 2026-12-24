import Smb.Level.Surface.LaneCross

/-! # `LaneCross`: up to his routine, and from his collision to the enemies -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem soon_start : soonS.startOk nowCells = true := by native_decide
theorem last_start : lastS.startOk nowCells = true := by native_decide
theorem soon_gate : soonS.gateOk Open.headOf nowCells = true := by native_decide
theorem last_gate : lastS.gateOk Open.headOf nowCells = true := by native_decide
theorem soon_ctrl : goOk soonS st8 (incJs soonS soon_walks.lim soon_walks.tock) = true := by native_decide
theorem last_ctrl : goOk lastS st8 (incJs lastS last_walks.lim last_walks.tock) = true := by native_decide
theorem soon_hurt : goOk soonS (stSmart 0) (tickJs soonS soon_walks.lim soon_walks.tock) = true := by native_decide
theorem last_hurt : goOk lastS (stSmart 0) (tickJs lastS last_walks.lim last_walks.tock) = true := by native_decide
theorem soon_size : goOk soonS (stSmart 1) (tickJs soonS soon_walks.lim soon_walks.tock) = true := by native_decide
theorem last_size : goOk lastS (stSmart 1) (tickJs lastS last_walks.lim last_walks.tock) = true := by native_decide
theorem soon_leave : leaveOk soonS = true := by native_decide
theorem last_leave : leaveOk lastS = true := by native_decide

end Smb.Level.Surface.Lanes
