import Smb.Exec.PoleSoonFall

/-! # The search of `Smb.Exec.PoleSoonFall` from the places 50368 / 16 to 50422 / 16, 10 movements to go, run natively -/
namespace Smb.Exec.PoleSoon
theorem ten_a : fallOk 10 50368 50422 = true := by native_decide
end Smb.Exec.PoleSoon
