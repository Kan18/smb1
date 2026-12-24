import Smb.Level.Surface.HitWays

/-! # The rest of the turn of a goomba that has just been stomped -/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- One that has just been stomped: its timer is not 0, so it stays flat, or it is erased behind the left edge. -/
def freshFollow (k : Foe) : Follow := { held := his ++ (moveKept k).held }
set_option maxRecDepth 100000 in
theorem own_fresh : ([0, 1] : List Foe).all (fun k =>
    late.tripOk (turnR [k.val] ++ "\ntrack 796 797\n") (some (0xAF08, [turnBox 0xAF08 0xF9 k (flatC k), turnBox 0xAF08 0xF9 k (offC k)])) none (freshFollow k) []
      [turnBox 0xC8FA 0xF7 k (backC ++ (flatC k ++ freshT k))] []) = true := by native_decide

end Smb.Level.Surface.Hits
