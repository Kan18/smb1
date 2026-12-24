import Smb.Level.Play.DueCut
import Smb.Level.Surface.DueArea

/-! # `Smb.Level.Play.Area.Due` for `dryNear`: the enemies, up to the loader with `$773` = 0 -/
namespace Smb.Level.Surface.Due
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem dryNear_tail : ∃ h, dryNear.tripOk h none none (foes [0x70B] []) dryNearKit.cutsBack0 (lastBack0 dryNearKit.downs) [] = true := ⟨tailHints, by native_decide⟩

end Smb.Level.Surface.Due
