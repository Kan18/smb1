import Smb.Level.Surface.MapHeadHints

/-! # `Smb.Level.Play.Area.Checks` for `mapped`: h8 -/
namespace Smb.Level.Surface.Map
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem map_h8 : mapKit.head st8 (lastBack mapKit.downs) waiting (mapKit.runs mapKit.incJ mapKit.moveJ []) :=
  ⟨nearHints ++ rowHints ++ calmHints, by native_decide⟩

end Smb.Level.Surface.Map
