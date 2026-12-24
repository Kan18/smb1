import Smb.Level.Surface.PurseLists

/-! # The short check of `PurseLists`: behind the collision, `$B15D` to `$AEF6`, with the coin cells -/
namespace Smb.Level.Surface.Purse

theorem glide_coins : glideC = true := by native_decide

#print axioms glide_coins
end Smb.Level.Surface.Purse
