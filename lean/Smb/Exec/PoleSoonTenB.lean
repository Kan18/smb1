import Smb.Exec.PoleSoonFall

/-! # The search of `Smb.Exec.PoleSoonFall` from the places 50422 / 16 to 50436 / 16, 10 movements to go, run natively -/
namespace Smb.Exec.PoleSoon
theorem ten_b : fallOk 10 50422 50436 = true := by native_decide
end Smb.Exec.PoleSoon
