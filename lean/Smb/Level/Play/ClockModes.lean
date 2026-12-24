import Smb.Level.Play.ClockDigits
import Smb.Level.Play.ClockStarts

/-!
# The frames in which only `RunGameTimer` can lower the game timer

`running`: the star flag's own task `$746` is 0 and `$0E` is not 5 when the frame starts. The cuts: the timers' loop, the pause,
the test of `$787`, the test for three zeros, the time-up flag `$759`, `$787` and the digits, and the return of `RunGameTimer`. The last one is there because
the jump that ends `RunGameTimer` is a call only for a part that starts at the routine's own stack level. The check of the frames
is in `ClockRunFrame`. Frames in which the star flag may turn the timer into points are not here: `EndingCuts`.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def tasks (l : List UInt8) : Cells := [(0x0E, .set l)]

def running : Follow := { held := [0x787, 0x7F8, 0x7F9, 0x7FA, 0x746, 0x759, 0x762] }
def runStart : Cells := (0x746, .set [0]) :: tasks [2, 3, 4, 6, 7, 8, 9, 0xA, 0xB, 0xC]

theorem clock_cover (r : Ram) (_ : passing.Mem r) : ∃ l ∈ clockAlts, ∀ d ∈ l, d.2.mem (r d.1) = true := clockAlts_cover r
theorem digit_cover (r : Ram) (m : clock.Mem r) : ∃ l ∈ digitAlts, ∀ d ∈ l, d.2.mem (r d.1) = true := digitAlts_cover (clock_mem m).digits

/-- Two cuts of which the second starts where the first ends. -/
def _root_.Smb.Sum.Cut.seq (i j : Cut) : Cut where
  pc := i.pc
  pre b := i.pre b && (i.after b).all fun y => y.pc == j.pc && j.pre y
  after b := (i.after b).flatMap j.after
  root := i.root

def Joint.seq {A : Area} (i j : Joint A) (hj : ∀ r, j.need r) : Joint A where
  cut := i.cut.seq j.cut
  eff r r' := ∃ m, i.eff r m ∧ j.eff m r'
  need := i.need
  sound := by
    intro x c hpc hpre f n
    simp only [Cut.seq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hpre
    refine (i.sound hpc hpre.1 f n).bind ?_
    rintro c1 ⟨⟨y, hy, g⟩, e1, s1⟩
    obtain ⟨h1, h2⟩ := hpre.2 y hy
    refine (j.sound h1 h2 g (hj _)).mono ?_
    rintro c2 ⟨⟨z, hz, g2⟩, e2, s2⟩
    exact ⟨⟨z, List.mem_flatMap.2 ⟨y, hy, hz⟩, g2⟩, ⟨_, e1, e2⟩, fun a ha => (s2 a ha).trans (s1 a ha)⟩

/-- The same joint, with the stack level that the solver gives the part behind it. -/
def Joint.rooted {A : Area} (j : Joint A) (s : UInt8) : Joint A where
  cut := { j.cut with root := s }
  eff := j.eff
  need := j.need
  sound := j.sound

/-- `RunGameTimer`, from `$B786` to behind its call at `$B792`. -/
def runJoint : Joint passing :=
  (resetJoint passing passing_reset).seq
    (digitsJoint passing passing_run (by decide) true fun _ _ m => (clock_mem (passing_mem.1 m)).clear) fun _ => trivial

/-- `$B7A0` counts up the time-up flag; the three digits are 0 there. -/
def TimeUp (r r' : Ram) : Prop := count r = 0 ∧ ∀ a, a < 0x800 → a ≠ 0x759 → r' a = r a

theorem only_759 {a : UInt16} (hn : a ≠ 0x759) : inRanges [(0x759, 0x759)] a = false := by
  simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false]
  bv_decide

def noDigits : Cells := digitSets (.set [0]) (.set [0]) (.set [0])

theorem passing_up : passing.casesOk clockHints 0xB7A0 0xB7A3 0xF7 [(0x759, 0x759)] [(noDigits, [])] = true := by native_decide

def upCut (g : Global) : Cut where
  pc := 0xB7A0
  pre b := b.s == 0xF7 && b.p.sub (.set flags) && low b && noDigits.all fun d => (known g b d.1).sub d.2
  after b := [pastBox b 0xB7A3 [(0x759, 0x759)] []]

def upJoint : Joint passing where
  cut := upCut passing.G
  eff := TimeUp
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [upCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have k : ∀ d ∈ noDigits, d.2.mem (c.p.ram d.1) = true := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    refine (Area.cases passing_up (List.mem_singleton.2 rfl)
      ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩ (mem_flags _ (VS.sub_sound h2 hh.p)) k f.mem).mono ?_
    rintro c' ⟨q, _⟩
    have same (a : UInt16) (ha : a < 0x800) (hn : a ≠ 0x759) : c'.p.ram a = c.p.ram a := q.same a ha (only_759 hn)
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 q fun d hd => absurd hd List.not_mem_nil⟩, ⟨?_, same⟩,
      fun a ha => same a (by revert a; decide) (by revert a; decide)⟩
    have z (a : UInt16) (h : (a, VS.set [0]) ∈ noDigits) : c.p.ram a = 0 := by simpa [VS.mem] using k _ h
    unfold count
    rw [z 0x7F8 (by simp [noDigits, digitSets]), z 0x7F9 (by simp [noDigits, digitSets]), z 0x7FA (by simp [noDigits, digitSets])]
    rfl

/-- The timers go down, pause, the test of `$787`, the test for three zeros, time up, `$787` and the digits, the return. -/
def runJoints : List (Joint passing × Follow) :=
  [(timersJoint passing passing_timers, running), (markJointAt passing passing_limits 0x811B, running),
   (forkJoint passing passing_limits 0xB764 clockAlts clock_cover, running),
   (forkJoint passing passing_limits 0xB769 digitAlts (fun r m => digit_cover r (passing_mem.1 m)), running), (upJoint.rooted 0xF7, running),
   (runJoint.rooted 0xF7, running),
   (markJointAt passing passing_limits 0xAF38, running)]

theorem run_start : passing.startOk (watched runStart running) = true := by native_decide

theorem run_needs (r : Ram) : Needs running runJoints r := by
  refine Needs.trivial (fun j hj r => ?_) r
  simp only [runJoints, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

end Smb.Level.Play
