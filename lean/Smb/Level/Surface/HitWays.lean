import Smb.Level.Surface.HitKit
import Smb.Level.Surface.LateMove
import Smb.Level.Surface.LateTurns

/-!
# The parts of a frame that never touch him, with `his` cells (as `LateOwnWays`, and with `$70B`)
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- As `stepOk` in `LateOwn.lean`, with `his` cells. -/
def stepOk (hints : String) (k : Foe) (pc e : UInt16) (s : UInt8) (kept : List UInt16) (pre : Cells) (posts : List Cells) : Bool :=
  late.familiesOk hints (.set [k.x]) pc e s (famOf (his ++ kept) [tailCase (turnC k) pre posts])
def ownAll : Follow := { held := his ++ allKept.held }
set_option maxRecDepth 100000 in
theorem own_first : late.tripOk (turnR []) (some (0xAF05, [turnBox 0xAF05 0xF9 0 []])) none ownAll [] [bodyBox 0xAF01] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem own_next : ([0, 1, 2, 3, 4] : List Foe).all (fun k =>
    late.tripOk (turnR []) (some (0xAF05, [turnBox 0xAF05 0xF9 (k + 1) []])) none ownAll [] [turnBox 0xAF08 0xF9 k []] []) = true := by native_decide
set_option maxRecDepth 100000 in
theorem own_in : ([0, 1] : List Foe).all (fun k =>
    late.tripOk (turnR [k.val]) (some (0xC8E0, [turnBox 0xC8E0 0xF7 k backC])) none ownAll [] [turnBox 0xAF05 0xF9 k (liveC k)] []) = true := by native_decide
set_option maxRecDepth 100000 in
theorem own_back : ([0, 1] : List Foe).all (fun k =>
    late.tripOk (turnR []) (some (0xAF08, [turnBox 0xAF08 0xF9 k []])) none ownAll [] [turnBox 0xD6D5 0xF7 k backC] []) = true := by native_decide

/-- An empty slot, and the star flag in it, do nothing to him: no condition. -/
theorem own_still : ([0, 1, 2, 3, 4] : List Foe).all (fun k => [offC k, flagC k].all fun q =>
    stepOk (turnR [k.val]) k 0xAF05 0xAF08 0xF9 (bodyStack ++ (if k = 0 then [] else wholeOf 0) ++ (if k = 1 then [] else wholeOf 1) ++ looksBut k) q [q]) = true := by
  native_decide
/-- The sixth slot, but for a power-up. -/
theorem own_six : [offC 5, itemC 0x30, itemC 0x31].all (fun q =>
    stepOk (turnR [5]) 5 0xAF05 0xAF08 0xF9 (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 5) q [offC 5, q]) = true := by native_decide

/-- Behind the collision (`$C8FA`): the movement and the way out. -/
theorem own_rest : ([0, 1] : List Foe).all (fun k => stepOk (turnR [k.val]) k 0xC8FA 0xD6D5 0xF7 (8 :: turnStack ++ looks ++ wholeOf (1 - k)) (offC k) [offC k] &&
    stepOk (turnR [k.val]) k 0xC8FA 0xD6D5 0xF7 (8 :: turnStack ++ looks ++ wholeOf (1 - k)) (deadC k) [offC k, deadC k]) = true := by native_decide
def ownMove (k : Foe) : Follow := { held := his ++ (moveKept k).held }
def ownStations (k : Foe) : List (Station late) := [(.opt, moveJoint k, ownMove k)]
set_option maxRecDepth 100000 in
theorem own_move : ([0, 1] : List Foe).all (fun k =>
    late.tripOk (turnR [k.val]) (some (0xAF08, [turnBox 0xAF08 0xF9 k (offC k), turnBox 0xAF08 0xF9 k (liveC k)])) none (ownMove k) (cuts2 (ownStations k))
      [turnBox 0xC8FA 0xF7 k (backC ++ liveC k)] []) = true := by native_decide

end Smb.Level.Surface.Hits
