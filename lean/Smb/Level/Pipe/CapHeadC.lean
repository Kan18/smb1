import Smb.Level.Pipe.CapKit

/-! # `Smb.Level.Play.Area.Checks` for `cap`: h8, hOpen -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem cap_h8 : capKit.head st8 (lastBack capKit.downs) waiting (capKit.runs capKit.incJ capKit.moveJ []) := ⟨headHints, by native_decide⟩
theorem cap_hOpen : capKit.head stOpen (lastOpen capKit.downs) waiting (capKit.runs capKit.incJ capKit.moveJ [0x756]) := ⟨headHints, by native_decide⟩

end Smb.Level.Pipe
