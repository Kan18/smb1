import Smb.Level.Surface.CastlePole

/-! # The table of his routine on the pole, with the screen's left edge on page `$B` (see `CastlePole`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem pole_table0 : last.casesOk poleHints 0xB0E9 0xB15A 0xF7 poleRanges (poleCases screens[0]!) = true := by native_decide

end Smb.Level.Surface.Home
