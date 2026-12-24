import Smb.Level.Surface.HitKit
import Smb.Level.Surface.LateNearChecks

/-! # `PlayerEnemyCollision` in the turn of slot 0 or 1 (`$C8F7` to `$C8FA`): the checks -/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def touchR (k : Foe) : String := turnR [k.val] ++ "\ntrack 791\ntrack 9f\ntrack 796 797\n"
/-- What the call keeps besides his cells. -/
def beyond (k : Foe) : List UInt16 := turnStack ++ looks ++ wholeOf (1 - k) ++ placeOf k ++ lookOf k
def before (k : Foe) : Follow := { held := his.filter (· != 0x0E) ++ beyond k, loose := outC }
def behind (k : Foe) : Follow := { held := his ++ beyond k ++ [k.state, timerOf k] }
def stompJ (k : Foe) : Joint late := if k = 0 then stompJ0 else stompJ1

/-- `$9F` and `$791` in the four cases: standing, going up, coming down, and behind a stomp. -/
inductive Way | flat | up | down | twice
def Way.cells : Way → Cells
  | .flat => [(0x0E, .set [8]), (0x9F, .set [0]), (0x791, .set [0])]
  | .up => [(0x0E, .set [8]), (0x9F, bytes (0x80 ≤ ·)), (0x791, .set [0])]
  | .down => [(0x0E, .set [8]), (0x9F, bytes fun u => 1 ≤ u && u < 0x80), (0x791, .set [0])]
  | .twice => [(0x0E, .set [8]), (0x9F, .set [0xFC]), (0x791, .set [1])]
def touchBox (pc : UInt16) (k : Foe) (l : Cells) : Box := turnBox pc 0xF7 k (backC ++ l)
/-- A goomba that walks: `js` are the cuts that it can get to. -/
def walkOk (k : Foe) (w : Way) (js : List (Station late)) : Bool :=
  late.tripOk (touchR k) (some (0xC8FA, [touchBox 0xC8FA k (walkC k), touchBox 0xC8FA k (flatC k ++ freshT k), touchBox 0xC8FA k (deadC k)])) none (before k) (cuts2 js)
    [touchBox 0xC8F7 k (walkC k ++ w.cells)] []
def stomps (k : Foe) : List (Station late) := [(.opt, stompJ k, behind k)]
set_option maxRecDepth 100000 in
theorem walk_flat : ([0, 1] : List Foe).all (fun k => walkOk k .flat (leaves (away (beyond k)))) = true := by native_decide
set_option maxRecDepth 100000 in
theorem walk_up : ([0, 1] : List Foe).all (fun k => walkOk k .up (leaves (away (beyond k)))) = true := by native_decide
set_option maxRecDepth 100000 in
theorem walk_down : ([0, 1] : List Foe).all (fun k => walkOk k .down (stomps k)) = true := by native_decide
set_option maxRecDepth 100000 in
theorem walk_twice : ([0, 1] : List Foe).all (fun k => walkOk k .twice (stomps k)) = true := by native_decide

/-- Flat, stunned, defeated, or erased by the drawing: nothing happens to him. With the star (`$79F`) even a flat goomba is hit, and is defeated then. -/
def idleOk (k : Foe) (l : Cells) (posts : List Cells) : Bool := late.familiesOk (touchR k) (.set [k.x]) 0xC8F7 0xC8FA 0xF7
  (famOf (his ++ beyond k) [tailCase (missTail k) ((0x0E, .set [8]) :: l) posts])
theorem touch_rest : ([0, 1] : List Foe).all (fun k => idleOk k (restC k) [restC k, deadC k]) = true := by native_decide
theorem touch_dead : ([0, 1] : List Foe).all (fun k => idleOk k (deadC k) [deadC k]) = true := by native_decide
theorem touch_gone : ([0, 1] : List Foe).all (fun k => idleOk k (offC k ++ unseenC k) [offC k]) = true := by native_decide
end Smb.Level.Surface.Hits
