import Smb.Level.Play.PrizeArea

/-! # The same while he is interrupted: he grows, is hurt or takes a flower (see `PrizeArea`) -/
namespace Smb.Level.Play.Prize
open Smb.Level.Play.Idle

set_option maxRecDepth 100000 in
theorem headI_ok : headOk movedHints [9, 0xA, 0xC] = true := by native_decide

end Smb.Level.Play.Prize
