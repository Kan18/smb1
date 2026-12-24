import Smb.Level.Surface.StrollStairs

/-! # From the pole into the stairs, and through them: the pole, and the stairs with some speed (see `StrollStairs`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem stays_back : last.casesOk backHints 0xB0E9 0xB15D 0xF5 backStaysRanges staysBack = true := by native_decide
set_option maxRecDepth 100000 in
theorem goes_back : last.casesOk backHints 0xB0E9 0xB15D 0xF5 backRanges goesBack = true := by native_decide
set_option maxRecDepth 100000 in
theorem gone_back : last.casesOk backHints 0xB0E9 0xB15D 0xF5 backRanges goneBack = true := by native_decide
set_option maxRecDepth 100000 in
theorem stair_goes : last.casesOk stairHints 0xB15A 0xB15D 0xF5 footRanges stairGoes = true := by native_decide
set_option maxRecDepth 100000 in
theorem stair_off : last.casesOk stairHints 0xB15A 0xB15D 0xF5 stayRanges stairOff = true := by native_decide
set_option maxRecDepth 100000 in
theorem stair_slip : last.casesOk stairHints 0xB15A 0xB15D 0xF5 shoveAirRanges stairSlip = true := by native_decide

end Smb.Level.Surface.Home
