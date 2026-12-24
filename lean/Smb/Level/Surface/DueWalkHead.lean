import Smb.Level.Play.DueCut
import Smb.Level.Surface.DueArea

/-! # `Smb.Level.Play.Area.Due` for `dryWalk`: from normal control to the enemies, with `$773` = 0 -/
namespace Smb.Level.Surface.Due
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem dryWalk_head : ∃ h, dryWalk.tripOk h (some (0xAEF6, lastBack0 dryWalkKit.downs)) none waiting (cuts2 (dryWalkKit.runs dryWalkKit.incJ dryWalkKit.moveJ [])) [gateBox st8] [] = true :=
  ⟨headHints, by native_decide⟩

end Smb.Level.Surface.Due
