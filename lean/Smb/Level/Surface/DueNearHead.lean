import Smb.Level.Play.DueCut
import Smb.Level.Surface.DueArea

/-! # `Smb.Level.Play.Area.Due` for `dryNear`: from normal control to the enemies, with `$773` = 0 -/
namespace Smb.Level.Surface.Due
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem dryNear_head : ∃ h, dryNear.tripOk h (some (0xAEF6, lastBack0 dryNearKit.downs)) none waiting (cuts2 (dryNearKit.runs dryNearKit.incJ dryNearKit.moveJ [])) [gateBox st8] [] = true :=
  ⟨nearHints, by native_decide⟩

end Smb.Level.Surface.Due
