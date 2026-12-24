import Smb.Level.Play.PrizeArea

/-! # The check of a frame without power-ups from its start to the enemies, in normal control (see `PrizeArea`) -/
namespace Smb.Level.Play.Prize
open Smb.Level.Play.Idle

set_option maxRecDepth 100000 in
theorem head8_ok : headOk movedHints [8] = true := by native_decide

end Smb.Level.Play.Prize
