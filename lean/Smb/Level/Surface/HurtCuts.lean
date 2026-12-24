import Smb.Level.Surface.HaltKit
import Smb.Level.Play.HurtLegs

/-! # The injury's cuts (Play/HurtCuts.lean) in the area `last` -/
namespace Smb.Level.Surface.Hurts
open Smb.Goal Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Play.Hurt

def lastHurts : Area.Hurts last where
  lim := last_limits
  size := by native_decide
  foe := by native_decide
  misc := by native_decide
  force5 := by native_decide
  force3 := by native_decide
  stomp j := List.all_eq_true.1 (by native_decide : (List.finRange 6).all (fun j : Foe => last.familiesOk cutHints (.set [j.x]) 0xD9E5 0xD9E8 0xF5 stompFam) = true) j (List.mem_finRange j)
  power := by native_decide
  need := fun _ => True
  fits := Halt.lastKit.fits
  loads := Area.loads last_loader
  keeps := by native_decide

end Smb.Level.Surface.Hurts
