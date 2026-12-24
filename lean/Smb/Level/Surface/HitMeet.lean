import Smb.Level.Surface.HitNear

/-!
# The floor and the other goomba (`$C8F1` to `$C8F7`)
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def meets (k : Foe) : List UInt16 := his ++ turnStack ++ looks ++ placeOf k ++ [8] ++ otherKept k
/-- A flat goomba that is not on the floor gets state 2 (`EnemyBGCStateData`). -/
def meetOk (hints : String) (k : Foe) (q C : Cells) (posts : List Cells) : Bool :=
  late.familiesOk hints (.set [k.x]) 0xC8F1 0xC8F7 0xF7 (famOf (meets k) [tailCase (missTail k) (q ++ C) (posts.map (· ++ C))])
def meetAll (hints : String) (k : Foe) (C : Cells) : Bool :=
  meetOk hints k (goneC k ++ unseenC k) C [offC k ++ unseenC k] && meetOk hints k (flatC k) C [restC k, deadC k] &&
  [walkC k, halfC k].all fun q => meetOk hints k q C [walkC k, restC k, deadC k]
theorem meet0 : meetAll (turnR [0]) 0 [] = true := by native_decide
theorem meet1_off : meetAll (turnR [0, 1] ++ meetR) 1 (offC 0) = true := by native_decide
theorem meet1_flag : meetAll (turnR [0, 1] ++ meetR) 1 (flagC 0) = true := by native_decide
theorem meet1_dead : meetAll (turnR [0, 1] ++ meetR) 1 (deadC 0) = true := by native_decide
end Smb.Level.Surface.Hits
