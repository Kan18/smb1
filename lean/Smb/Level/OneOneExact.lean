import Smb.Level.Surface.CommonWhole
import Smb.Plan.Check

/-!
# World 1-1 takes 1943 frames, exactly

`any_1943`: no clean input shorter than 1943 frames leaves World 1-1, by any route. `leaves_1943`: the recorded run does it in 1943. `exact_1943` puts them together: 1943 is the least number of frames.

"Clean" is the statement's one assumption, `NoOverflow`: the offsets of the picture buffers stay within their limits.
-/
namespace Smb.Level
open Smb.Goal Smb.Plan

/-- **No clean input shorter than 1943 frames leaves World 1-1.** -/
theorem any_1943 : CpuCleanBound 1943 := Surface.Common.bound_1943

/-- These inputs, from power-on, leave World 1-1, with no buffer overflow and no fault. -/
def Leaves (inputs : List UInt8) : Prop := left (NES.runFrames inputs initial) = true ∧ NoOverflow inputs ∧ cpuFault inputs = false

/-- **The recorded run** does it in 1943 frames. -/
theorem leaves_1943 : ∃ inputs, inputs.length = 1943 ∧ Leaves inputs := ⟨tasInputs.take 1943, by native_decide, Plan.Check.tas_leaves.2.1, Plan.Check.tas_leaves.2.2.1, Plan.Check.tas_leaves.2.2.2⟩

/-- **1943 is the least number of frames in which World 1-1 can be left.** -/
theorem exact_1943 : (∃ inputs, inputs.length = 1943 ∧ Leaves inputs) ∧ ∀ inputs, Leaves inputs → 1943 ≤ inputs.length :=
  ⟨leaves_1943, fun inputs h => Nat.le_of_not_lt fun l => by have := (any_1943 inputs l h.2.1).1; rw [h.1] at this; cases this⟩

#print axioms any_1943
#print axioms exact_1943
end Smb.Level
