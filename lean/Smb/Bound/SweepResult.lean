import Smb.Bound.SweepAll
import Smb.Bound.SweepRank
import Smb.Level.Pipe.Witness
import Smb.Plan.Check

/-! # A concrete lower bound, with a separate, replay-based upper bound

Only the upper bounds use a search witness. The all_inputs theorem rules out
pipe entry, level exit and CPU faults through 195 completed inputs even
without the NoOverflow hypothesis used in the full level goal.
-/
namespace Smb.Bound.Sweep
open Smb Smb.Plan Smb.Goal Smb.Level Smb.Level.Pipe

def keys : Keys := [0x770,0x772,0x73C,0x71E,0x7A0,0x77F,0x0E,0x77A,0x7A2,0x773]

def charges : Nat := 163

theorem no_early_control {c d : Plan.Core} {k : Nat} {E : Cls}
    (boot : Boot.Start c) (p : Until pipeSpec E 0 c k d) (hit : control d.p.ram) :
    charges ≤ k := Batches.no_control boot p hit

theorem handoff (deadline : Nat) :
    Leg pipeSpec deadline (Seed initialLayer) (Mature Batches.at163 charges) :=
  Batches.handoff deadline

theorem no_early_pipe : pipeSpec.Bound (32 + charges + 1) := Batches.pipe

theorem no_early_exit : CpuCleanBound (32 + charges + 1) := Batches.exitBound

theorem arbitrary_inputs (inputs : List UInt8) (shorter : inputs.length < 32 + charges + 1)
    (clean : NoOverflow inputs) :
    left (NES.runFrames inputs initial) = false ∧ cpuFault inputs = false :=
  no_early_exit inputs shorter clean

theorem all_inputs (l : List UInt8) (short : l.length < 32 + charges + 1) :
    left (NES.runFrames l initial) = false ∧
    pipeRam (ramOf (NES.runFrames l initial)) = false ∧ cpuFault l = false :=
  Batches.every_input l short

theorem pipe_ceiling {n : Nat} (h : pipeSpec.Bound n) : n ≤ 563 := by
  obtain ⟨_,hit,clean,_⟩ := Pipe.tas_pipe
  apply Nat.le_of_not_gt
  intro longer
  have no := (h (tasInputs.take 563) (by rw [Pipe.tas_length];omega)
    ((assumes_pipe _).2 clean)).1
  unfold at' at hit
  rw [no] at hit
  exact Bool.false_ne_true hit

theorem ceiling {n : Nat} (h : CpuCleanBound n) : n ≤ 1943 := by
  obtain ⟨_,hit,clean,_⟩ := Plan.Check.tas_leaves
  apply Nat.le_of_not_gt
  intro longer
  have len : (tasInputs.take 1943).length = 1943 := by native_decide
  have no := (h (tasInputs.take 1943) (by rw [len];omega) clean).1
  unfold at' at hit
  rw [no] at hit
  exact Bool.false_ne_true hit

/-- Fuel exhaustion is rejection, never an assumed path truncation. -/
example : initialLayer.cert (policy 0 keys) 1 = false := by native_decide

#print axioms handoff
#print axioms no_early_control
#print axioms all_inputs
#print axioms arbitrary_inputs
#print axioms no_early_pipe
#print axioms pipe_ceiling
#print axioms ceiling
end Smb.Bound.Sweep
