import Smb.Level.Surface.RiseRest

/-! # On his way up near the floor: his feet and sides, still on his way up, with one push at most. A check. -/
namespace Smb.Level.Surface.Falling
open Smb.Abs Smb.Sum Smb.Level.Play

theorem rest_up : lowOk (bytes (0x80 ≤ ·)) = true := by native_decide

end Smb.Level.Surface.Falling
