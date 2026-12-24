import Smb.Level.Play.DueCut
import Smb.Level.Surface.DueArea

/-! # `Smb.Level.Play.Area.Due` for `dryWalk`: the enemies, up to the loader with `$773` = 0 -/
namespace Smb.Level.Surface.Due
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem dryWalk_tail : ∃ h, dryWalk.tripOk h none none (foes [0x70B] []) dryWalkKit.cutsBack0 (lastBack0 dryWalkKit.downs) [] = true := ⟨tailHints, by native_decide⟩

end Smb.Level.Surface.Due
