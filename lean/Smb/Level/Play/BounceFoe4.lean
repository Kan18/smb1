import Smb.Level.Play.BounceFoes

/-! # The checks of slot 4's turn in `passing`: its enemy and its number (see `BounceFoes`) -/
namespace Smb.Level.Play.Bounce

set_option maxRecDepth 100000 in
theorem foe4_ok : foeOk 4 = true := by native_decide
theorem num4_ok : numOk numHints 4 (numCases 4) = true := by native_decide
theorem score4_ok : numOk scoreHints 4 (scoreCases 4) = true := by native_decide

end Smb.Level.Play.Bounce
