import Smb.Level.Surface.ScoreKit

/-!
# The hints for a goomba's own turn

`moveR`, in the kit, takes the routines that move or test an enemy apart by its state; here they are also taken apart by the time of its number, and its interval timer `$796+k` is followed: a goomba that has just been trodden
flat gets its timer, so it does not get up in the same turn.
-/
namespace Smb.Level.Surface.Score
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def timeR (k : Foe) : String := s!"splitcb {hex (0x12C + k.val)} 8000 ffff 30\n" ++
  String.join (["c905", "bf02", "bf0f", "bf63", "bfad", "c998", "dc41", "dc52", "e143", "da11", "da33"].map fun f => s!"psplit {f} {hex (0x1E + k.val)} {hex (0x12C + k.val)}\n")
def restR (h : String) : String := h.replace " 58-59" " 58-59 796-797" ++ "\ntrack 796 797\n"
def ownR0 : String := restR (turnR [0] ++ moveR 0 ++ timeR 0)
def ownR1 (o : Goon) : String := restR (turnR [0, 1] ++ meetR ++ (if o == .walk then allR else "") ++ moveR 1 ++ timeR 1)
end Smb.Level.Surface.Score
