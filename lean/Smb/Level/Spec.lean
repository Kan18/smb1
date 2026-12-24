import Smb.Plan.Interface

/-!
# What a level's theorem is about

A `Spec` is everything the NES side has to know about a level (or about any other goal):

* `out`, the event whose time is bounded (1-1: the world or level byte has moved on in game mode);
* `ok`, what is assumed of a run at every instruction boundary (1-1: the VRAM buffer offsets are
  within limits). A later level uses its own limits here; the proofs below never look inside.

Both are predicates on the 2 KB of RAM that do not read the stack page, because the NMI sequence
pushes onto it between two handler runs.

`Spec.Bound S n` is the acceptance statement: an input sequence shorter than `n` frames on which
`ok` holds throughout has not shown `out`, and no CPU-side guard has tripped.
`Smb.Level.oneOne` is World 1-1, and `bound_oneOne` says its `Bound` is `Plan.CpuCleanBound`.
-/
namespace Smb.Level
open Smb.Plan Smb.Goal

abbrev Ram := UInt16 → UInt8

/-- RAM below `$800` outside the stack page. -/
def Seen (a : UInt16) : Prop := a < 0x800 ∧ (a < 0x100 ∨ 0x200 ≤ a)

instance (a : UInt16) : Decidable (Seen a) := by unfold Seen; infer_instance

structure Spec where
  out : Ram → Bool
  ok : Ram → Bool
  out_congr : ∀ r r' : Ram, (∀ a, Seen a → r a = r' a) → out r = out r'
  ok_congr : ∀ r r' : Ram, (∀ a, Seen a → r a = r' a) → ok r = ok r'
  /-- The event cannot show while the title screen's mode byte is zero, as in frames 0 to 32. -/
  out_mode : ∀ r : Ram, r 0x770 = 0 → out r = false

/-- RAM of the NES as a function. -/
def ramOf (s : NES) : Ram := fun a => byte s (a &&& 0x7FF).toNat

namespace Spec
variable (S : Spec)

def outN (s : NES) : Bool := S.out (ramOf s)
def okN (s : NES) : Bool := S.ok (ramOf s)

/-- `Goal.goClean` for `S.ok`. -/
def goClean : Nat → NES → Bool
  | 0, _ => true
  | n + 1, s => s.frameDone || (S.okN (CPU.step.run s).2 && goClean n (CPU.step.run s).2)

/-- `Goal.runClean` for `S.ok`. -/
def runClean : List UInt8 → NES → Bool
  | [], s => S.okN s
  | b :: l, s => S.okN s && S.goClean NES.frameFuel (startFrame b s) && runClean l (NES.frame b 0 s)

/-- The run's assumption, at every instruction from power-on. -/
def Assumes (inputs : List UInt8) : Prop := S.runClean inputs initial = true

/-- **The acceptance statement of a level.** -/
def Bound (n : Nat) : Prop :=
  ∀ inputs : List UInt8, inputs.length < n → S.Assumes inputs →
    S.outN (NES.runFrames inputs initial) = false ∧ cpuFault inputs = false

variable {δ : Type} [Device δ]

/-- The assumption holds at each of the first `k` instruction boundaries of a handler run. -/
def Clean (t : Mach δ) (k : Nat) : Prop := ∀ j, j ≤ k → S.ok (Mach.run j t).p.ram = true

/-- The event shows at none of the first `k` instruction boundaries. -/
def Quiet (t : Mach δ) (k : Nat) : Prop := ∀ j, j ≤ k → S.out (Mach.run j t).p.ram = false

end Spec

/-! ## World 1-1 -/

/-- World 1-1, with the goal's `left` and buffer limits. -/
def oneOne : Spec where
  out := leftRam
  ok := cleanRam
  out_congr r r' h := by
    unfold leftRam; rw [h 0x770 (by decide), h 0x75F (by decide), h 0x75C (by decide)]
  ok_congr r r' h := by
    unfold cleanRam; rw [h 0x300 (by decide), h 0x340 (by decide), h 0x770 (by decide), h 0x772 (by decide)]
  out_mode r h := by unfold leftRam; rw [h]; rfl

theorem outN_oneOne (s : NES) : oneOne.outN s = left s := rfl
theorem okN_oneOne (s : NES) : oneOne.okN s = cleanAt s := rfl

theorem goClean_oneOne (n : Nat) (s : NES) : oneOne.goClean n s = Goal.goClean n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [Spec.goClean, Goal.goClean, okN_oneOne, ih]

theorem runClean_oneOne (l : List UInt8) (s : NES) : oneOne.runClean l s = Goal.runClean l s := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih => simp only [Spec.runClean, Goal.runClean, okN_oneOne, goClean_oneOne, ih]

theorem bound_oneOne (n : Nat) : oneOne.Bound n ↔ CpuCleanBound n := by
  unfold Spec.Bound CpuCleanBound Spec.Assumes NoOverflow
  simp only [runClean_oneOne, outN_oneOne]

end Smb.Level
