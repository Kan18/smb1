import Smb.Level.Surface.Late
import Smb.Level.Play.NapJoint

/-! # The timers' loop in `late` -/
namespace Smb.Level.Surface.Naps
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
theorem loop_rest : late.casesOk napHints 0x8100 0x8119 0xFC restRanges restCases = true := by native_decide
theorem loop_zero : late.casesOk dropHints 0x8100 0x8119 0xFC clockRanges (dropCases (napT 0)) = true := by native_decide
theorem loop_one : late.casesOk dropHints 0x8100 0x8119 0xFC clockRanges (dropCases (napT 1)) = true := by native_decide
theorem loop_ok : NapOk late := ⟨loop_rest, loop_zero, loop_one⟩
end Smb.Level.Surface.Naps
