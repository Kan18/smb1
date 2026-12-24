import Smb.Level.Surface.NearKit

/-! # `Smb.Level.Play.Area.Checks` for `near`: h8, hOpen -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_h8 : nearKit.head st8 (lastBack nearKit.downs) waiting (nearKit.runs nearKit.incJ nearKit.moveJ []) := ⟨nearHints, by native_decide⟩
theorem near_hOpen : nearKit.head stOpen (lastOpen nearKit.downs) waiting (nearKit.runs nearKit.incJ nearKit.moveJ [0x756]) := ⟨nearHints, by native_decide⟩

end Smb.Level.Surface
