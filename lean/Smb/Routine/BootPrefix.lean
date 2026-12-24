import Smb.FrameReuse

/-!
# The first frames ignore the controller

From power-on and reset, the game doesn't strobe the controller until its eighth frame: for the first seven, every input
byte gives the same state, up to the pad byte `NES.frame` itself records (`FrameReuse.canonical`). `boot_prefix` says so
for every input sequence of at most seven frames, checked by running each of the 256 bytes on each of those frames.

From the eighth frame the pad is read, and the bytes `$06FC` and `$074A` hold what was read. Experiments
(`scratch/agent4-startup`) find the states otherwise the same up to frame 32, when the title menu first reads the pad.
That would need the read bytes shown dead, which an exhaustive run can't do: it is the abstract checker's job.
-/
namespace Smb.Routine.BootPrefix
open Smb

deriving instance DecidableEq for NES

/-- The run with the controller idle. -/
def boot (k : Nat) : NES := NES.runFrames (List.replicate k 0) initial

/-- Each of the first seven frames gives the same state for every input byte. -/
def bootCheck : Bool :=
  (List.range 7).all fun k =>
    let s := boot k
    let t := FrameReuse.canonical (boot (k + 1))
    (List.range 256).all fun b => decide (FrameReuse.canonical (NES.frame (UInt8.ofNat b) 0 s) = t)

theorem boot_check : bootCheck = true := by native_decide

theorem boot_succ (k : Nat) : boot (k + 1) = NES.frame 0 0 (boot k) := by
  simp only [boot, NES.runFrames, List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem runFrames_concat (l : List UInt8) (b : UInt8) (s : NES) :
    NES.runFrames (l ++ [b]) s = NES.frame b 0 (NES.runFrames l s) := by
  simp only [NES.runFrames, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem boot_frame (k : Nat) (hk : k < 7) (b : UInt8) :
    FrameReuse.canonical (NES.frame b 0 (boot k)) = FrameReuse.canonical (boot (k + 1)) := by
  have h := List.all_eq_true.mp boot_check k (List.mem_range.mpr hk)
  have h2 := List.all_eq_true.mp h b.toNat (List.mem_range.mpr b.toNat_lt)
  rw [UInt8.ofNat_toNat] at h2
  exact of_decide_eq_true h2

/-- **The first seven frames ignore the controller.** -/
theorem boot_prefix (l : List UInt8) (hl : l.length ≤ 7) :
    FrameReuse.canonical (NES.runFrames l initial) = FrameReuse.canonical (boot l.length) := by
  suffices h : ∀ n, ∀ l : List UInt8, l.length = n → n ≤ 7 →
      FrameReuse.canonical (NES.runFrames l initial) = FrameReuse.canonical (boot n) from h _ l rfl hl
  intro n
  induction n with
  | zero => intro l hl _; rw [List.length_eq_zero_iff.mp hl]; rfl
  | succ n ih =>
    intro l hl hn
    rcases List.eq_nil_or_concat l with h | ⟨l', b, rfl⟩
    · subst h; cases hl
    · have hl' : l'.length = n := by simp at hl; omega
      rw [List.concat_eq_append, runFrames_concat, FrameReuse.canonical_frame_congr _ _ (ih l' hl' (by omega)) b 0]
      exact boot_frame n (by omega) b

/-- So the controller can't change anything that doesn't depend on the frame's own pad byte. -/
theorem boot_ram (l : List UInt8) (hl : l.length ≤ 7) : (NES.runFrames l initial).ram = (boot l.length).ram := by
  have h := congrArg NES.ram (boot_prefix l hl)
  exact h

theorem boot_unmodelled (l : List UInt8) (hl : l.length ≤ 7) :
    (NES.runFrames l initial).unmodelled = (boot l.length).unmodelled := by
  have h := congrArg NES.unmodelled (boot_prefix l hl)
  exact h

/-- The idle run stays in the model through those frames. -/
theorem boot_supported : (List.range 8).all (fun k => !(boot k).unmodelled) = true := by native_decide

end Smb.Routine.BootPrefix
