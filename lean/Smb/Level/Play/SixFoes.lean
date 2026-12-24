import Smb.Level.Play.SixKit

/-! # `SixKit`: the enemies -/
namespace Smb.Level.Play.Prize
open Smb.Level.Play.Idle
set_option maxRecDepth 100000
theorem six_foes : sixAlts.all sixFoesOk = true := by native_decide
end Smb.Level.Play.Prize
