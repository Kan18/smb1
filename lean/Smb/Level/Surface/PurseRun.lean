import Smb.Level.Surface.PurseLists

/-! # The slow check of `PurseLists`: the collision, `$B15A` to `$B15D`, with the coin cells -/
namespace Smb.Level.Surface.Purse

theorem run_coins : runC = true := by native_decide

#print axioms run_coins
end Smb.Level.Surface.Purse
