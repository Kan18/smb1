import Smb.Level.Spec

/-!
# The earliest entry into 1-1's bonus-room pipe: the statement

`pipeSpec` is the goal "Mario starts going down a pipe in World 1-1": game mode 1, task 3, world and
level zero, and `$0E` (the player's routine) = 3, vertical pipe entry. In 1-1 the only pipe with an
enterable top is the bonus pipe. Leaving 1-1 counts as the event too: it cannot happen early, and
with it `pipeSpec.out` is `oneOne.out` or the pipe event, so a bound for this goal is a bound for
1-1 up to the same frame (`Bound.oneOne`).

The assumption is the 1-1 one, `cleanRam` (`assumes_pipe`: `Assumes` is `NoOverflow`).

`Earliest` is the target: no clean input shorter than 563 frames shows the event. The recorded
run shows it after exactly 563 inputs (`Smb.Level.Pipe.Witness.tas_pipe`): the handler entered in
frame 562, at charge 530, sets `$0E` = 3.
-/
namespace Smb.Level.Pipe
open Smb.Plan Smb.Goal Smb.Level

/-- Game mode 1, task 3, World 1-1, and the player's routine is vertical pipe entry. -/
def pipeRam (r : Ram) : Bool :=
  r 0x770 == 1 && r 0x772 == 3 && r 0x75F == 0 && r 0x75C == 0 && r 0x0E == 3

/-- The bonus-pipe entry, or leaving 1-1; under the 1-1 buffer limits. -/
def pipeSpec : Spec where
  out r := leftRam r || pipeRam r
  ok := cleanRam
  out_congr r r' h := by
    unfold leftRam pipeRam
    rw [h 0x770 (by decide), h 0x75F (by decide), h 0x75C (by decide), h 0x772 (by decide),
      h 0x0E (by decide)]
  ok_congr r r' h := by
    unfold cleanRam; rw [h 0x300 (by decide), h 0x340 (by decide), h 0x770 (by decide), h 0x772 (by decide)]
  out_mode r h := by unfold leftRam pipeRam; rw [h]; rfl

theorem out_pipe (r : Ram) : pipeSpec.out r = (oneOne.out r || pipeRam r) := rfl

/-- Away from pipe entry, the event is the 1-1 exit. -/
theorem out_pipe_false (r : Ram) (h0 : r 0x0E ≠ 3) (h1 : oneOne.out r = false) :
    pipeSpec.out r = false := by
  rw [out_pipe, h1]
  simp only [pipeRam, Bool.false_or, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  exact Or.inr h0

theorem okN_pipe (s : NES) : pipeSpec.okN s = cleanAt s := rfl

theorem goClean_pipe (n : Nat) (s : NES) : pipeSpec.goClean n s = Goal.goClean n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [Spec.goClean, Goal.goClean, okN_pipe, ih]

theorem runClean_pipe (l : List UInt8) (s : NES) : pipeSpec.runClean l s = Goal.runClean l s := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih => simp only [Spec.runClean, Goal.runClean, okN_pipe, goClean_pipe, ih]

theorem assumes_pipe (l : List UInt8) : pipeSpec.Assumes l ↔ NoOverflow l := by
  unfold Spec.Assumes NoOverflow; rw [runClean_pipe]

/-- A bound for the pipe is a bound for leaving 1-1. -/
theorem Bound.oneOne {n : Nat} (h : pipeSpec.Bound n) : oneOne.Bound n := by
  intro l hl ha
  have ha' : pipeSpec.Assumes l := by
    unfold Spec.Assumes at ha ⊢; rw [runClean_pipe]; rwa [runClean_oneOne] at ha
  obtain ⟨h1, h2⟩ := h l hl ha'
  refine ⟨?_, h2⟩
  unfold Spec.outN at h1 ⊢
  rw [out_pipe, Bool.or_eq_false_iff] at h1
  exact h1.1

/-- **The target.** No input of fewer than 563 frames that keeps the buffer offsets within limits
starts going down 1-1's bonus pipe (or leaves 1-1), and none trips a CPU-side guard. -/
def Earliest : Prop := pipeSpec.Bound 563

#print axioms out_pipe_false
#print axioms assumes_pipe
#print axioms Bound.oneOne
end Smb.Level.Pipe
