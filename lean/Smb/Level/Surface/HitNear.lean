import Smb.Level.Surface.HitKit
import Smb.Level.Surface.LateNearChecks
import Smb.Level.Surface.LateOwnDead0

/-!
# A live goomba's turn under control: from `$C8E0` to behind the box (`$C8F1`)

The drawing erases a goomba below the screen (`$B6+k` = 2) and the turn runs on. Then `$3D8+k` is not 0, and the collision routine finds nobody.
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def nearOk (k : Foe) (q : Cells) (b : Fin 3) : Bool :=
  late.familiesOk (turnR [k.val] ++ bitsR) (.set [k.x]) 0xC8E0 0xC8F1 0xF7 (famOf (his ++ turnStack ++ looks ++ placeOf k ++ wholeOf (1 - k))
    [tailCase (missTail k) (ctrlC ++ [(Foe.high k, highs b)] ++ q) [goneC k ++ unseenC k, q]])
def nearAll (k : Foe) : Bool := [walkC k, halfC k, flatC k].all fun q => ([0, 1, 2] : List (Fin 3)).all (nearOk k q)
theorem near0 : nearAll 0 = true := by native_decide
theorem near1 : nearAll 1 = true := by native_decide

end Smb.Level.Surface.Hits
