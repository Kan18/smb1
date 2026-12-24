import Smb.Level.Surface.SmartKit
import Smb.Level.Surface.MapHints

/-! # Hurt, and his routine has run, in `lullLast`: from the enemies to the end of the frame, with the loader's reason -/
namespace Smb.Level.Surface.Rest
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

theorem last_smart_tail : lullLast.tripOk (tailHints ++ Map.markHints ++ Open.foeHints) none none (foes [] small) (cuts2 lastKit.tailSmart) lastSmart [] = true := by native_decide

end Smb.Level.Surface.Rest
