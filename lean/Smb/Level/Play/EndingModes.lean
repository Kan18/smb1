import Smb.Level.Play.EndingLoader

/-!
# The kinds of frame while 1-1 ends

`EndKind`: what the star flag in slot `k` does in the frame, one kind for each value or range of its task `$746`, its height and its
timer. For each kind there are the cells the frame starts with (`start`), how the frame is followed (`mode`) and its cuts (`joints`).
A power-up can take the sixth slot from the star flag: from there `gone` follows the frame. `early` and `idle` are the frames with no
star flag: while `$0E` is not 5 or 6, and while it is; `after` are those in which a power-up has taken its slot. The checks of the
frames are in `EndingFrame…`.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-! ## Two more joints -/

/-- The box of a frame's start with its cells in order, as the solver needs them. -/
def sortCut : Cut where
  pc := 0x80E4
  pre _ := true
  after b := [{ b with cells := b.cells.mergeSort fun a b => a.1 ≤ b.1 }]

def sortJoint : Joint passing where
  cut := sortCut
  eff r r' := r' = r
  sound := fun {x _} _ _ f _ => Thru.here f.hold.bad (f.mem.quiet passing_limits)
    ⟨⟨_, List.mem_singleton.2 rfl, f.code, f.ctrl, { f.hold with cells := fun d hd => f.hold.cells d (List.mem_mergeSort.1 hd) }, f.mem⟩, rfl, fun _ _ => rfl⟩

/-- One of two cuts at the same instruction, whichever fits the box. -/
def _root_.Smb.Sum.Cut.or (i j : Cut) : Cut where
  pc := i.pc
  pre b := i.pre b || j.pre b
  after b := if i.pre b then i.after b else j.after b
  root := i.root

def Joint.or {A : Area} (i j : Joint A) (h : i.cut.pc = j.cut.pc) (hi : ∀ r, i.need r) (hj : ∀ r, j.need r) : Joint A where
  cut := i.cut.or j.cut
  eff r r' := i.eff r r' ∨ j.eff r r'
  sound := by
    intro x c hpc hpre f _
    by_cases k : i.cut.pre x = true
    · refine (i.sound hpc k f (hi _)).mono ?_
      rintro c' ⟨⟨y, hy, g⟩, e, s⟩
      exact ⟨⟨y, by simp only [Cut.or, k, if_true]; exact hy, g⟩, .inl e, s⟩
    · have k' : j.cut.pre x = true := by simpa [Cut.or, k] using hpre
      refine (j.sound (hpc.trans h) k' f (hj _)).mono ?_
      rintro c' ⟨⟨y, hy, g⟩, e, s⟩
      exact ⟨⟨y, by simp only [Cut.or, k]; exact hy, g⟩, .inr e, s⟩

/-- A joint that also tells what the box in front of it knows of one cell. -/
def Joint.knowing {A : Area} (j : Joint A) (d : UInt16 × VS) : Joint A where
  cut := { j.cut with pre := fun b => j.cut.pre b && (known A.G b d.1).sub d.2 }
  eff r r' := d.2.mem (r d.1) = true ∧ j.eff r r'
  need := j.need
  sound := by
    intro x c hpc hpre f n
    simp only [Bool.and_eq_true] at hpre
    refine (j.sound hpc hpre.1 f n).mono ?_
    rintro c' ⟨h1, h2, h3⟩
    exact ⟨h1, ⟨VS.sub_sound hpre.2 (known_mem f.hold d.1), h2⟩, h3⟩

/-- A box with some cells known better. -/
def withCells (b : Box) (l : Cells) : Box := { b with cells := l.foldl (fun l d => Cells.set l d.1 d.2) b.cells }

/-- A joint tried in several cases. The cases are made inside the cut, since boxes that stop at one cut are joined. -/
def Joint.split {A : Area} (j : Joint A) (cases : List Cells) (cover : ∀ r, A.Mem r → ∃ l ∈ cases, ∀ d ∈ l, d.2.mem (r d.1) = true) : Joint A where
  cut := { j.cut with pre := fun b => cases.all fun l => j.cut.pre (withCells b l), after := fun b => cases.flatMap fun l => j.cut.after (withCells b l) }
  eff := j.eff
  need := j.need
  sound := by
    intro x c hpc hpre f n
    obtain ⟨l, hl, h⟩ := cover _ f.mem
    have f' : A.Fit (withCells x l) c := ⟨f.code, f.ctrl, { f.hold with cells := fun d hd => (mem_sets hd).elim (h d) (f.hold.cells d) }, f.mem⟩
    refine (j.sound (x := withCells x l) hpc (List.all_eq_true.1 hpre l hl) f' n).mono ?_
    rintro c' ⟨⟨y, hy, g⟩, e⟩
    exact ⟨⟨y, List.mem_flatMap.2 ⟨l, hl, hy⟩, g⟩, e⟩

/-! ## The timer into points

The solver does not see at `$D327` that the timer is not 0, so that case is run too. Nothing is said of what it leaves. -/

def zeroPre : Cells := (addends.map fun a => (a, .set [0])) ++ digitSets (.set [0]) (.set [0]) (.set [0])
def zeroReq : Cells := digitSets (.set [0]) (.set [0]) (.set [0])
def zeroFam : List Family := [⟨digitWrites 0xF7, [⟨zeroPre, [[]]⟩]⟩]
theorem zero_ok : passing.familiesOk callHints .top 0xD327 0xD331 0xF7 zeroFam = true := by native_decide

def zeroJoint : Joint passing :=
  stretchJoint passing zero_ok (digitWrites 0xF7) zeroReq [[]] (by native_decide) (by decide) (fun _ => True) fun _ m _ h =>
    ⟨_, List.mem_singleton.2 rfl, _, List.mem_singleton.2 rfl, fun d hd => by
      rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
        simp [VS.mem, (clock_mem (passing_mem.1 m)).clear a ha]
      · exact h d hd⟩

theorem unit_pc : unitJoint.cut.pc = zeroJoint.cut.pc := by
  unfold unitJoint Joint.atLevel digitsJoint digitsCut zeroJoint stretchJoint stretchCut; rfl

/-- One off the timer, if there is one. -/
def payJoint : Joint passing :=
  (unitJoint.or zeroJoint unit_pc (fun _ => trivial) fun _ => trivial).split digitAlts fun _ m => digitAlts_cover (clock_mem (passing_mem.1 m)).digits

/-! ## The kinds -/

inductive EndKind
  /-- `$746` is 0 and `$0E` is not 5 or 6: Mario has not reached the end of his walk. -/
  | early
  /-- `$746` is 0 or 1: the wait for the timer's last digit. -/
  | digit
  /-- The timer is turned into points. -/
  | points
  /-- The flag is at the top. -/
  | top
  /-- The flag goes up. -/
  | raise
  /-- The wait behind it; the timer may be over in this frame. -/
  | last
  /-- The wait, and the timer is not over in this frame. -/
  | wait
  deriving DecidableEq

def digitCells : List UInt16 := [0x7F8, 0x7F9, 0x7FA]
def stageCells : List UInt16 := [0x72C, 0x72F, 0x732]
def ends : UInt16 × VS := (0x0E, .set [5, 6])
def walks : UInt16 × VS := (0x0E, .set [2, 3, 4, 7, 8, 9, 0xA, 0xB, 0xC])
def others (k : Slot) : Cells := (allSlots.filter (· ≠ k)).map fun j => (idOf j, tame j)
def allTame : Cells := allSlots.map fun j => (idOf j, tame j)
def lows : Cells := [(0x30, .set (bytesFrom 0 48)), (0x31, .set (bytesFrom 0 48)), (0x32, .set (bytesFrom 0 48))]

/-- The star flag in slot `k`, and the castle read. -/
def flagged (k : Slot) : Cells := lows ++ castle ++ others k ++ [(idOf k, .set [0x31]), (onOf k, .set [1])]

def EndKind.cells (k : Slot) : EndKind → Cells
  | .early => [walks, (0x746, .set [0]), (topOf k, .set [0x90])]
  | .digit => [ends, (0x746, .set [0, 1]), (topOf k, .set [0x90])]
  | .points => [ends, (0x746, .set [2]), (topOf k, .set [0x90])]
  | .top => [ends, (0x746, .set [3]), (topOf k, .set [0x71])]
  | .raise => [ends, (0x746, .set [3]), (topOf k, .set (bytesFrom 0x72 31))]
  | .last => [ends, (0x746, .set [4])]
  | .wait => [ends, (0x746, .set [4]), (waitOf k, some1)]
def EndKind.start (k : Slot) (d : EndKind) : Cells := flagged k ++ d.cells k

/-- What of the star flag's own numbers may change, outside the cuts. -/
def EndKind.held (k : Slot) : EndKind → List UInt16
  | .early => [0x746, topOf k]
  | .digit => topOf k :: digitCells
  | .points | .top | .raise => 0x746 :: topOf k :: digitCells
  | .last => digitCells
  | .wait => 0x746 :: 0x77F :: waitOf k :: digitCells
def EndKind.loose : EndKind → Cells
  | .early => []
  | .digit => [ends, (0x746, .set [1, 2])]
  | .last => [ends, (0x746, .set [5])]
  | _ => [ends]
def EndKind.mode (k : Slot) (d : EndKind) : Follow := { held := stageCells ++ [idOf k, onOf k] ++ d.held k, loose := others k ++ d.loose }
/-- Behind the task that sets it, the wait is followed too. -/
def EndKind.modeB (k : Slot) (d : EndKind) : Follow := if d = .top then { d.mode k with held := waitOf k :: (d.mode k).held } else d.mode k

/-- A power-up has the sixth slot. -/
def EndKind.goneHeld : EndKind → List UInt16
  | .early => [0x746]
  | .digit | .last => digitCells
  | _ => 0x746 :: digitCells
def EndKind.gone (d : EndKind) : Follow := { held := stageCells ++ d.goneHeld, loose := allTame ++ d.loose }

theorem alive_pc (s : UInt8) (h : s ∈ ([0xF3, 0xF5, 0xF7] : List UInt8)) : (aliveAt s h).cut.pc = 0xB15D := by
  unfold aliveAt stretchJoint stretchCut; rfl
theorem alive_need (s : UInt8) (h : s ∈ ([0xF3, 0xF5, 0xF7] : List UInt8)) (r : Ram) : (aliveAt s h).need r := by
  unfold aliveAt stretchJoint; trivial
def EndKind.alive : EndKind → Joint passing
  | .early => (aliveAt 0xF3 (by decide)).or (aliveAt 0xF7 (by decide)) ((alive_pc _ _).trans (alive_pc _ _).symm) (alive_need _ _) (alive_need _ _)
  | _ => aliveAt 0xF5 (by decide)
def EndKind.power : EndKind → Joint passing
  | .early => powerAt 0xF1 (by decide)
  | _ => powerAt 0xEF (by decide)

/-- The cuts at the flag's own turn. -/
def EndKind.task (k : Slot) : EndKind → List (Joint passing)
  | .points => [zerosJoint, emptyJoint k, payJoint]
  | .top => [waitJoint k]
  | .raise => [raiseJoint k]
  | _ => []

/-- The turns of the slots from `a` to before `b`. -/
def turnsOf (a b : Nat) : List (Joint passing) := (allSlots.filter fun j => a ≤ j.val && j.val < b).map floatJoint
def markAlive : Joint passing := markJointAt passing passing_limits 0xB15D

/-- The first cuts of a frame. -/
def EndKind.ticks (k : Slot) (d : EndKind) : List (Joint passing) := if d = .wait then [ticksJoint k] else []
/-- Up to the flag's turn. -/
def EndKind.lead (k : Slot) (d : EndKind) : List (Joint passing) := (if k.val = 5 then [d.alive] else []) ++ turnsOf 0 k.val
/-- Behind a power-up in the sixth slot. -/
def goneTurns : List (Joint passing) := (markAlive :: turnsOf 0 6).map (Joint.knowing · (0x1B, tame 5))
def EndKind.taken (k : Slot) (d : EndKind) : List (Joint passing) := if k.val = 5 then d.power :: goneTurns else []

/-- All cuts of a frame. -/
def EndKind.joints (k : Slot) (d : EndKind) : List (Joint passing × Follow) :=
  (sortJoint, d.mode k) :: (d.ticks k).map (·, d.mode k) ++ (d.lead k).map (·, d.mode k) ++ (d.task k).map (·, d.modeB k) ++
  (turnsOf k.val 6).map (·, d.modeB k) ++ (d.taken k).map (·, d.gone) ++ [(lateJoint, d.modeB k)]

/-! ## Without a star flag -/

def plainStart : Cells := lows ++ allTame
def slotCells : List UInt16 := allSlots.map idOf ++ allSlots.map onOf ++ allSlots.map topOf
def earlyStart : Cells := plainStart ++ [walks, (0x746, .set [0])]
def earlyMode : Follow := { held := 0x746 :: stageCells, loose := allTame }
def earlyBack : Follow := { held := 0x746 :: stageCells ++ slotCells }
def idleStart : Cells := plainStart ++ [ends, (0x746, .set [0, 1])]
def idleMode : Follow := { held := stageCells ++ digitCells, loose := allTame ++ [ends, (0x746, .set [1])] }
def idleBack : Follow := { held := 0x746 :: stageCells ++ digitCells ++ slotCells, loose := [ends] }
def afterStart : Cells := plainStart ++ castle ++ [ends, (0x746, .set [0, 1, 2, 3, 4])]

def earlyJoints : List (Joint passing × Follow) := [(sortJoint, earlyMode), (earlyJoint, earlyBack)]
def idleJoints : List (Joint passing × Follow) := [(sortJoint, idleMode), (earlyJoint, idleBack)]
def afterJoints : List (Joint passing × Follow) := [(sortJoint, idleMode), (lateJoint, idleMode)]

end Smb.Level.Play
