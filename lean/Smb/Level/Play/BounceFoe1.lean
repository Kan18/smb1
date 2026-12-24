import Smb.Level.Play.BounceFoes

/-! # The checks of slot 1's turn in `passing`: its enemy and its number (see `BounceFoes`) -/
namespace Smb.Level.Play.Bounce

set_option maxRecDepth 100000 in
theorem foe1_ok : foeOk 1 = true := by native_decide
theorem num1_ok : numOk numHints 1 (numCases 1) = true := by native_decide
theorem score1_ok : numOk scoreHints 1 (scoreCases 1) = true := by native_decide

end Smb.Level.Play.Bounce
