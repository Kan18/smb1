import Smb.Level.Pipe.BlankKit

/-! # `Smb.Level.Play.Area.Checks` for `blank`: h8, hOpen -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem blank_h8 : blankKit.head st8 (lastBack blankKit.downs) waiting (blankKit.runs blankKit.incJ blankKit.moveJ []) := ⟨headHints, by native_decide⟩
theorem blank_hOpen : blankKit.head stOpen (lastOpen blankKit.downs) waiting (blankKit.runs blankKit.incJ blankKit.moveJ [0x756]) := ⟨headHints, by native_decide⟩

end Smb.Level.Pipe
