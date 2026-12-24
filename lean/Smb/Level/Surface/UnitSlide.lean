import Smb.Level.Play.EndingPhaseCuts

/-!
# The frames in which he slides down the pole, or walks and `$746` is still 0: the cuts

`slideJoints`: `$0E` = 4, `$746` = `$747` = 0. The cuts are those of `arrivedJoints`; behind the timers' loop the digits and `$746` are followed too, and `$0E` is 2 to 6
all the time (3 is a pipe: "down" is held while he slides, and nothing is said of the place). `standJoints`: `$0E` = 5, `$746` = 0, and `$787` alone, which only the timers' loop changes. The checks are in `UnitSlideFrame` and `UnitStandFrame`.
-/
namespace Smb.Level.Surface.Unit
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface

def slides : UInt16 × VS := (0x0E, .set [2, 3, 4, 5, 6])
def slideSt : Cells := [(0x0E, .set [4]), (0x30, .set (bytesFrom 0 48)), (0x31, .set (bytesFrom 0 48)), (0x32, .set (bytesFrom 0 48)), (0x746, .set [0]), (0x747, .set [0])]
def slideWatch : Follow := { held := [0x77F, 0x09, 0x747, 0x746] ++ digitCells, loose := [slides] }

/-- At `$AEFE`, behind his own routine, the trail knows `$0E` and the solver's box does not. This cut needs what the trail knows and tells the box. -/
def slidCut : Cut where
  pc := 0xAEFE
  pre b := low b
  after b := [withCells b [slides]]

def slidJoint : Joint passing where
  cut := slidCut
  eff r r' := r' = r
  need r := slides.2.mem (r 0x0E) = true
  sound := fun {x c} _ _ f n => Thru.here f.hold.bad (f.mem.quiet passing_limits) ⟨⟨_, List.mem_singleton.2 rfl, f.code, f.ctrl,
    { f.hold with cells := fun d hd => (mem_sets hd).elim (fun h => by rw [List.mem_singleton.1 h]; exact n) (f.hold.cells d) }, f.mem⟩, rfl, fun _ _ => rfl⟩

def slideJoints : List (Joint passing × Follow) :=
  [(sortJoint, resting), (pauseJoint passing passing_limits, resting), (loopJoint, slideWatch), (slidJoint, slideWatch)]

theorem Follow.loose_in {m : Follow} {d : UInt16 × VS} (hd : d ∈ m.loose) {r a : Ram} (s : m.Still r a) (h : d.2.mem (r d.1) = true) : d.2.mem (a d.1) = true :=
  (s.2 d hd).elim (fun e => by rw [e]; exact h) id

theorem slide_needs {r : Ram} (h4 : r 0x0E = 4) : Needs resting slideJoints r := by
  have free (a : Ram) : Needs slideWatch ([] : List (Joint passing × Follow)) a := True.intro
  refine ⟨fun h => absurd h (by decide), fun a s => ⟨True.intro, fun b e => ⟨fun h => absurd h (by decide), fun a' s' => ⟨True.intro, fun b' e' =>
    ⟨fun h => absurd h (by decide), fun x s2 => ⟨True.intro, fun y k => ⟨fun _ => free y, fun z s3 => ⟨?_, fun w _ => free w⟩⟩⟩⟩⟩⟩⟩⟩
  have e : b = a := e
  have e' : b' = a' := e'
  obtain ⟨v, e1, e2⟩ := k
  have e1 : Phasing x v := e1
  have e2 : Counted v y := e2
  have y4 : y 0x0E = 4 := by
    rw [e2.2 _ (by decide), e1.same _ (by decide) (by decide), s2.1 _ (by decide), e', s'.1 _ (by decide), e, s.1 _ (by decide), h4]
  exact Follow.loose_in (m := slideWatch) (d := slides) (by simp [slideWatch]) s3 (by rw [show slides.1 = 0x0E from rfl, y4]; decide)

def standSt : Cells := [(0x0E, .set [5]), (0x30, .set (bytesFrom 0 48)), (0x31, .set (bytesFrom 0 48)), (0x32, .set (bytesFrom 0 48)), (0x746, .set [0])]
def standWatch : Follow := { held := [0x787] }
def standJoints : List (Joint passing × Follow) :=
  [(sortJoint, standWatch), (timersJoint passing passing_timers, standWatch), (markJointAt passing passing_limits 0x811B, standWatch)]

theorem slide_start : passing.startOk (Play.watched slideSt resting) = true := by native_decide
theorem stand_start : passing.startOk (Play.watched standSt standWatch) = true := by native_decide

end Smb.Level.Surface.Unit
