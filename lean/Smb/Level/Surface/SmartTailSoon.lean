import Smb.Level.Surface.SmartKit
import Smb.Level.Surface.MapHints

/-! # Hurt, and his routine has run, in `lullSoon`: from the enemies to the end of the frame, with the loader's reason -/
namespace Smb.Level.Surface.Rest
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

theorem soon_smart_tail : lullSoon.tripOk (tailHints ++ Map.markHints ++ Open.foeHints) none none (foes [] small) (cuts2 soonKit.tailSmart) lastSmart [] = true := by native_decide

end Smb.Level.Surface.Rest
