import Smb.Level.Play.ShrinkCuts

/-! # The short checks of the frames of an interrupted Mario (see `ShrinkCuts`) -/
namespace Smb.Level.Play.Shrink
open Smb.Level Smb.Sum Smb.Level.Play.Idle

/-! ## His routine, the scroll, and below the screen -/

theorem start_ok : passing.startOk idleM.held = true := by native_decide
theorem gate_ok : passing.tripOk goingHints (some (0x80F0, [gateBox []])) none idleM [] [startBox []] [] = true := by native_decide
theorem front_ok : frontOk goingHints (shrinkC [0, 1]) stillM 0xB0E9 0xF7 (hurtC [0, 1] ++ homeC) = true := by native_decide
theorem move_ok : passing.tripOk goingHints (some (0xB15A, [box 0xB15A 0xF7 (hurtC [1] ++ homeC)])) none stillM (cuts2 [(.must, sizeJ, stillM)]) [box 0xB0E9 0xF7 (hurtC [1] ++ groundC ++ homeC)] [] = true := by native_decide
theorem deep_ok : passing.tripOk headHints (some (0xAEF6, [box 0xAEF6 0xF9 []])) none feetM (cuts2 deepJs) [box 0xB15D 0xF7 (doneC [0, 1])] [] = true := by native_decide

/-! ## He is drawn -/

theorem odd_ok : lookOk (oddJs drawM) oddly [1] (drawM []) = true := by native_decide
theorem even_ok : lookOk (evenJs drawM) twice [1] (drawM []) = true := by native_decide
theorem due_ok : lookOk dueJs fourth [1] (drawM []) = true := by native_decide
theorem odd_calm : lookOk (oddJs calmM) oddly [0] (calmM []) = true := by native_decide
theorem even_calm : lookOk (evenJs calmM) evenly [0] (calmM []) = true := by native_decide

/-! ## The rest of the frame -/

theorem rest_ok : passing.tripOk sizeHints none none stillM (cuts2 (restJs stillM)) [box 0xAF19 0xF9 (restSt [3, 6, 9, 0xA, 0xC])] [] = true := by native_decide
theorem flag_ok : passing.tripOk sizeHints none none flagM (cuts2 (restJs flagM)) [box 0xAF19 0xF9 (restSt [4])] [] = true := by native_decide

end Smb.Level.Play.Shrink
