import Smb.Level.Surface.CastleSliding

/-! # How far he slides in one frame, from each height (see `Shaft.stepCase`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem step_table : (surfaceShaft.screens.all fun sc => last.casesOk holdHints 0xB0E9 0xB15D 0xF7 slideRanges (surfaceShaft.stepCases sc)) = true := by native_decide

end Smb.Level.Surface.Home
