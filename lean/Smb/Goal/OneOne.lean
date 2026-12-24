import Smb.Game

/-!
# The World 1-1 statement

`ExitBound 1943`: no input leaves 1-1 in fewer than 1,943 frames, and none of those runs leaves
the model. The TAS leaves on frame 1,943 exactly.

**Startup convention.** An exit requires gameplay mode as well as a nonzero world or level byte.
This excludes uninitialized startup RAM and title-screen demos.

**The no-overflow assumption.** `VRAM_Buffer1` has 63 bytes and nothing checks its length, so a
run can overflow it into `$0340` and on through later bytes. `NoOverflow` rules that out as an
assumption about the run, on the two offsets, at every instruction and not just at frames' ends,
since an offset can rise and be reset within a frame. Every result here is conditional on this assumption.

During play, `$0340` stays within the buffer's 34 bytes. Outside play it can't: every area load
draws whole columns through it, reaching `$0340` = 144, in the TAS too.
-/
namespace Smb.Goal

/-- The state after the first `i` frames of `inputs`. `at' inputs (f + 1)` is the end of frame `f`. -/
def at' (inputs : List UInt8) (i : Nat) : NES := NES.runFrames (inputs.take i) initial

def byte (s : NES) (a : Nat) : UInt8 := s.ram.get! a
def inGame (s : NES) : Bool := byte s 0x770 == 1

/-- Gameplay is active and world or level has moved on. Both are zero-indexed.
The mode guard excludes power-on RAM and title-screen demo states. It does not
exclude corruption of these bytes during gameplay. -/
def left (s : NES) : Bool := inGame s && (byte s 0x75F != 0 || byte s 0x75C != 0)

/-- No run of fewer than `n` frames has left 1-1 or the model. -/
def ExitBound (n : Nat) : Prop :=
  ∀ inputs : List UInt8, inputs.length < n →
    let s := NES.runFrames inputs initial
    left s = false ∧ s.unmodelled = false

/-- The limit on `VRAM_Buffer1_Offset`. From here the last byte of a block entry, `$8B02`, still
lands in the buffer. The TAS's 1-1 reaches 42. -/
def cleanLimit : UInt8 := 0x34

/-- The limit on `VRAM_Buffer2_Offset` during play: the buffer's size. The TAS reaches 29. -/
def cleanLimit2 : UInt8 := 0x21

/-- The limit on `VRAM_Buffer2_Offset` otherwise, which an area load reaches. -/
def loadLimit2 : UInt8 := 0x90

/-- The game is running a level, rather than loading one or showing a screen. -/
def inPlay (s : NES) : Bool := inGame s && byte s 0x772 == 3

def cleanAt (s : NES) : Bool :=
  byte s 0x300 ≤ cleanLimit && byte s 0x340 ≤ (if inPlay s then cleanLimit2 else loadLimit2)

/-- A frame's start. -/
def startFrame (b : UInt8) (s : NES) : NES := { s with pad0 := b, pad1 := 0, polls := 0, frameDone := false }

/-- Every instruction of a frame's loop, as `NES.frame.go` runs them, ends within the contract. -/
def goClean : Nat → NES → Bool
  | 0, _ => true
  | n + 1, s => s.frameDone || (cleanAt (CPU.step.run s).2 && goClean n (CPU.step.run s).2)

/-- Every instruction of a run ends within the contract. -/
def runClean : List UInt8 → NES → Bool
  | [], s => cleanAt s
  | b :: l, s => cleanAt s && goClean NES.frameFuel (startFrame b s) && runClean l (NES.frame b 0 s)

def NoOverflow (inputs : List UInt8) : Prop := runClean inputs initial = true

/-- A prefix of a clean run is clean. -/
theorem runClean_take (l : List UInt8) (s : NES) (j : Nat) (h : runClean l s = true) : runClean (l.take j) s = true := by
  induction l generalizing s j with
  | nil => simpa using h
  | cons b l ih =>
    simp only [runClean, Bool.and_eq_true] at h
    cases j with
    | zero => simpa [runClean] using h.1.1
    | succ j =>
      simp only [List.take_succ_cons, runClean, Bool.and_eq_true]
      exact ⟨h.1, ih _ _ h.2⟩

/-- The old goal under the assumption: 1-1 not left, and the whole `unmodelled` flag clear. -/
def CleanBound (n : Nat) : Prop :=
  ∀ inputs : List UInt8, inputs.length < n → NoOverflow inputs →
    left (NES.runFrames inputs initial) = false ∧ (NES.runFrames inputs initial).unmodelled = false

end Smb.Goal
