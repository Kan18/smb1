import Smb.Level.Play.BounceFoes

/-! # The checks of slot 0's turn in `passing`: its enemy and its number (see `BounceFoes`) -/
namespace Smb.Level.Play.Bounce

set_option maxRecDepth 100000 in
theorem foe0_ok : foeOk 0 = true := by native_decide
theorem num0_ok : numOk numHints 0 (numCases 0) = true := by native_decide
theorem score0_ok : numOk scoreHints 0 (scoreCases 0) = true := by native_decide

end Smb.Level.Play.Bounce
