import Smb.Level.Play.SixKit

/-! # `SixKit`: behind the enemies -/
namespace Smb.Level.Play.Prize
open Smb.Level.Play.Idle
set_option maxRecDepth 100000
theorem six_start : bare.startOk [0x14, 0x1B, 0x131, 0x746, 0x7F8, 0x0E] = true := by native_decide
theorem six_drawn : sixDrawnOk = true := by native_decide
theorem six_last : sixLastOk = true := by native_decide
end Smb.Level.Play.Prize
