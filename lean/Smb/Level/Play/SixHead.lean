import Smb.Level.Play.SixKit

/-! # `SixKit`: the head of the frame in normal control -/
namespace Smb.Level.Play.Prize
open Smb.Level.Play.Idle
set_option maxRecDepth 100000
theorem six_head8 : sixHeadOk [8] = true := by native_decide
end Smb.Level.Play.Prize
