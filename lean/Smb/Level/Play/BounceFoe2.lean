import Smb.Level.Play.BounceFoes

/-! # The checks of slot 2's turn in `passing`: its enemy and its number (see `BounceFoes`) -/
namespace Smb.Level.Play.Bounce

set_option maxRecDepth 100000 in
theorem foe2_ok : foeOk 2 = true := by native_decide
theorem num2_ok : numOk numHints 2 (numCases 2) = true := by native_decide
theorem score2_ok : numOk scoreHints 2 (scoreCases 2) = true := by native_decide

end Smb.Level.Play.Bounce
