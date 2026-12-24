import Smb.Level.Surface.RiseRest

/-! # On his way up near the floor: his feet and sides, behind a ceiling, with one push at most. A check. -/
namespace Smb.Level.Surface.Falling
open Smb.Abs Smb.Sum Smb.Level.Play

theorem rest_hit : lowOk (.set [1]) = true := by native_decide

end Smb.Level.Surface.Falling
