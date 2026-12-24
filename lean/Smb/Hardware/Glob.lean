import Smb.Hardware.Hyp
import Smb.Boot.WatchRun

/-!
# The whole run, observed

`runO` is `Watch.runFrames` on `Obs`: the same frames, the same instructions, plus the log of
read values and the hijack flag. The flag is reset whenever an NMI is taken (`ostep`); it is
bookkeeping for one handler run and does not touch the machine (`runO_w`).
-/
namespace Smb.Hardware.Glob
open Smb Smb.Plan Smb.Goal TapeSim

/-- One instruction of the observed NES; the hijack flag restarts at each NMI. -/
def ostep (o : Obs) : Obs :=
  if Bus.nmiPolled (stepQ.run o).2 then { (CPU.step.run o).2 with hij := false } else (CPU.step.run o).2

theorem ostep_w (o : Obs) : (ostep o).w = (CPU.step.run o.w).2 := by
  unfold ostep; split <;> exact obs_step o

theorem ostep_log (o : Obs) : ∃ l, (ostep o).log = o.log ++ l := by
  unfold ostep; split <;> exact step_log o

/-- A frame's start. -/
def startO (b : UInt8) (o : Obs) : Obs := ⟨⟨startFrame b o.w.nes, o.w.fault⟩, o.log, o.hij, o.n⟩

/-- `Watch.frame.go` on `Obs`. -/
def goO : Nat → Obs → Obs
  | 0, o => ⟨⟨{ o.w.nes with unmodelled := true }, true⟩, o.log, o.hij, o.n⟩
  | k + 1, o => if o.w.nes.frameDone then o else goO k (ostep o)

def frameO (b : UInt8) (o : Obs) : Obs := goO NES.frameFuel (startO b o)

def runO (l : List UInt8) (o : Obs) : Obs := l.foldl (fun o b => frameO b o) o

theorem goO_w (k : Nat) (o : Obs) : (goO k o).w = Watch.frame.go k o.w := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih =>
    show (if o.w.nes.frameDone then o else goO k (ostep o)).w = Watch.frame.go (k + 1) o.w
    unfold Watch.frame.go
    split
    · rfl
    · rw [ih, ostep_w]

theorem frameO_w (b : UInt8) (o : Obs) : (frameO b o).w = Watch.frame b o.w := goO_w _ _

theorem runO_w (l : List UInt8) (o : Obs) : (runO l o).w = Watch.runFrames l o.w := by
  induction l generalizing o with
  | nil => rfl
  | cons b l ih =>
    show (runO l (frameO b o)).w = Watch.runFrames l (Watch.frame b o.w)
    rw [ih, frameO_w]

theorem goO_log (k : Nat) (o : Obs) : ∃ l, (goO k o).log = o.log ++ l := by
  induction k generalizing o with
  | zero => exact ⟨[], by simp [goO]⟩
  | succ k ih =>
    show ∃ l, (if o.w.nes.frameDone then o else goO k (ostep o)).log = _
    split
    · exact ⟨[], by simp⟩
    · obtain ⟨l₁, h₁⟩ := ostep_log o
      obtain ⟨l₂, h₂⟩ := ih (ostep o)
      exact ⟨l₁ ++ l₂, by rw [h₂, h₁, List.append_assoc]⟩

theorem runO_log (l : List UInt8) (o : Obs) : ∃ x, (runO l o).log = o.log ++ x := by
  induction l generalizing o with
  | nil => exact ⟨[], by simp [runO]⟩
  | cons b l ih =>
    obtain ⟨l₁, h₁⟩ := goO_log NES.frameFuel (startO b o)
    obtain ⟨l₂, h₂⟩ := ih (frameO b o)
    refine ⟨l₁ ++ l₂, ?_⟩
    show (runO l (frameO b o)).log = _
    rw [h₂]; show (goO _ _).log ++ l₂ = _; rw [h₁, List.append_assoc]; rfl

/-- The NES inside the observed run is the NES's own run. -/
theorem nes_step (o : Obs) : (ostep o).w.nes = (CPU.step.run o.w.nes).2 := by
  rw [ostep_w]; exact (Boot.WatchSim.step o.w).1

theorem goO_nes (k : Nat) (o : Obs) : (goO k o).w.nes = NES.frame.go k o.w.nes := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih =>
    show (if o.w.nes.frameDone then o else goO k (ostep o)).w.nes = NES.frame.go (k + 1) o.w.nes
    unfold NES.frame.go
    split
    · rfl
    · rw [ih, nes_step]

end Smb.Hardware.Glob
