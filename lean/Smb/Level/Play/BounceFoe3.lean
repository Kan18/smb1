import Smb.Level.Play.BounceFoes

/-! # The checks of slot 3's turn in `passing`: its enemy and its number (see `BounceFoes`) -/
namespace Smb.Level.Play.Bounce

set_option maxRecDepth 100000 in
theorem foe3_ok : foeOk 3 = true := by native_decide
theorem num3_ok : numOk numHints 3 (numCases 3) = true := by native_decide
theorem score3_ok : numOk scoreHints 3 (scoreCases 3) = true := by native_decide

end Smb.Level.Play.Bounce
