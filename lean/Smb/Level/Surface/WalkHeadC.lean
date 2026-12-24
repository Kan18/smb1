import Smb.Level.Surface.WalkKit

/-! # `Smb.Level.Play.Area.Checks` for `walk`: h8, hOpen -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_h8 : walkKit.head st8 (lastBack walkKit.downs) waiting (walkKit.runs walkKit.incJ walkKit.moveJ []) := ⟨headHints, by native_decide⟩
theorem walk_hOpen : walkKit.head stOpen (lastOpen walkKit.downs) waiting (walkKit.runs walkKit.incJ walkKit.moveJ [0x756]) := ⟨headHints, by native_decide⟩

end Smb.Level.Surface
