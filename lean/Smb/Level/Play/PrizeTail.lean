import Smb.Level.Play.PrizeArea

/-! # The short checks of a frame without power-ups: its start, what comes after the enemies, and the loader (see `PrizeArea`) -/
namespace Smb.Level.Play.Prize
open Smb.Level.Play.Idle

set_option maxRecDepth 100000 in
theorem upless_loader : upless.routineOk loaderHints 0xAF92 0xF9 = true := by native_decide
theorem start_ok : bare.startOk [0x746, 0x7F8, 0x0E] = true := by native_decide
theorem drawn_ok : drawnOk movedHints = true := by native_decide
theorem last_ok : lastOk movedHints = true := by native_decide

end Smb.Level.Play.Prize
