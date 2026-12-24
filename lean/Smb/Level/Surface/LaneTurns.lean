import Smb.Level.Surface.LaneKit

/-! # `LaneKit`: the rest of the turns of slots 0 and 1, and the ways into and out of them -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem turns0 : turnOk 0 (turnTl 0 []) mates0 = true := by native_decide
theorem turns1 : turnOk 1 (turnTl 1 pace0) mates1 = true := by native_decide
theorem turns2 : turnOk 1 (turnTl 1 []) mates1 = true := by native_decide
theorem idles0 : idleOk 0 [] mates0 = true := by native_decide
theorem idles1 : idleOk 1 [] (Foe.speed 0 :: mates1) = true := by native_decide
theorem intos : ([0, 1] : List Foe).all (fun k => [rowOn k rowHeight, deadFoe k].all (intoOk k)) = true := by native_decide
theorem backs : ([0, 1] : List Foe).all backOk = true := by native_decide
theorem firsts : late.tripOk (turnR []) (some (0xAF05, [turnAt 0xAF05 0 []])) none allHeld [] [bodyAt 0xAF01] [] = true := by native_decide
theorem nexts : ([0, 1, 2, 3, 4] : List Foe).all (fun k => late.tripOk (turnR []) (some (0xAF05, [turnAt 0xAF05 (k + 1) []])) none allHeld [] [turnAt 0xAF08 k []] []) = true := by native_decide

end Smb.Level.Surface.Lanes
