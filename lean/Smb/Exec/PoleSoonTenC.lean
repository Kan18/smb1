import Smb.Exec.PoleSoonFall

/-! # The search of `Smb.Exec.PoleSoonFall` from the places 50436 / 16 to 50448 / 16, 10 movements to go, run natively -/
namespace Smb.Exec.PoleSoon
theorem ten_c : fallOk 10 50436 50448 = true := by native_decide
end Smb.Exec.PoleSoon
