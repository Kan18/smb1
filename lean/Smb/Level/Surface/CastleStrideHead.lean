import Smb.Level.Surface.CastleStride

/-! # The first half of a frame of the walk (see `CastleStride`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem last_strideStart : last.startOk strideWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_strideGate : last.gateOk frameHints strideWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_strideHead : last.tripOk wayHeadHints (some (0xAEF6, lastWay)) none strideHead headCutsS [gateBox stWay] [] = true := by native_decide

set_option maxRecDepth 100000 in
theorem last_poleStart : last.startOk poleWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_poleGate : last.gateOk frameHints poleWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_poleHead : last.tripOk wayHeadHints (some (0xAEF6, lastWay)) none poleHead headCutsP [gateBox stWay] [] = true := by native_decide

end Smb.Level.Surface.Home
