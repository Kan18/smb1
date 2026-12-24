import Smb.Level.Play.PrizeArea

/-! # The check of the enemies' turn without power-ups (see `PrizeArea`) -/
namespace Smb.Level.Play.Prize
open Smb.Level.Play.Idle

set_option maxRecDepth 100000 in
theorem foes_ok : foesOk movedHints = true := by native_decide

end Smb.Level.Play.Prize
