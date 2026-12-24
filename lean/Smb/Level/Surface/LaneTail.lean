import Smb.Level.Surface.LaneKit

/-! # `LaneKit`: the slots 2 to 5, and the tail -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem rests : ([2, 3, 4] : List Foe).all (fun k => [offC k, flagC k].all fun q => late.familiesOk (turnR [k.val]) (.set [k.x]) 0xAF05 0xAF08 0xF9
  (famOf (bothBut k) [tailCase (turnC k ++ modeC) q [q]])) = true := by native_decide
theorem sixes : [offC 5, itemC 0x30, itemC 0x31].all (fun q => late.familiesOk (turnR [5]) (.set [(5 : Foe).x]) 0xAF05 0xAF08 0xF9
  (famOf (bothBut 5) [tailCase (turnC 5 ++ modeC) q [offC 5, q]])) = true := by native_decide
theorem piece_floatey : pieceOn 0xAF10 (turnAt 0xAF08 5 []) = true := by native_decide
theorem piece_draw : drawOn [] [] = true := by native_decide
theorem piece_sky : skies.all (fun u => drawOn u unseenV) = true := by native_decide
theorem piece_blocks : pieceOn 0xAF29 (bodyAt 0xAF1C) = true := by native_decide
theorem piece_misc : ([Cls.off, .live, .dead] : List Cls).all (fun q => kinds.all fun h => miscOk (stateOf q) (later h)) = true := by native_decide
theorem piece_whirl : pieceOn 0xAF32 (bodyAt 0xAF2C) = true := by native_decide
theorem piece_flag : flagOk = true := by native_decide
theorem piece_timer : ends.all timerOk = true := by native_decide
theorem piece_colour : bareOn 0xAF67 (bareAt 0xAF38) = true := by native_decide
theorem piece_end : late.tripOk lightR none none tailHeld (cuts2 endJs) [bareAt 0xAF67] [] = true := by native_decide

end Smb.Level.Surface.Lanes
