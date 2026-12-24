import Smb.Level.Play.BounceDue
import Smb.Level.Play.CrossJoint
import Smb.Level.Play.Drift
import Smb.Level.Play.ShrinkCuts

/-!
# The enemies' turns, and what fills the first picture buffer there

From `$AEF6` to `$AF10`, in `passing` with `$746` = 0, six turns: the enemy in slot `k`, and then the number of points it shows (`FloateyNumbersRoutine`). None of it touches the struck blocks, the
loader's task or `$773`. The buffer is as before, or the frame is `Loud`: the points of a slot were added to the score in this frame (`$12C+k` went on from `$2B`), or he has just taken a flower or been hurt,
and his colours changed (`$747` is `$FF`). Fireworks (kind `$16`) score too, so there must be none; they come only behind the end
of a level. Nothing here is about one level.
-/
namespace Smb.Level.Play.Bounce
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play.Idle Smb.Level.Play.Shrink

/-- The number of slot `k`: what it shows, and for how long. -/
def numAt (k : Foe) : UInt16 := 0x110 + k.val.toUInt16
def numT (k : Foe) : UInt16 := 0x12C + k.val.toUInt16

/-- The struck blocks' cells. -/
def blocksL : List UInt16 := ([0, 1] : List Two).flatMap fun k => slotL.map (nth · k)
theorem blocks_mem {k : Two} {a : UInt16} (h : a ∈ slotL) : nth a k ∈ blocksL := List.mem_flatMap.2 ⟨k, two_mem k, List.mem_map.2 ⟨a, h, rfl⟩⟩
def keptL : List UInt16 := blocksL ++ [0x71F, 0x773, 0x746, 0x7F8]
/-- A number's time is only set to `$30`, and `$747` to `$FF`. -/
def looseC : Cells := foeSlots.map (fun j => (numT j, .set [0x30])) ++ [(0x747, .set [0xFF])]
def quietM : Follow := { held := keptL ++ [0x300, 0x301], loose := looseC }
def loudM : Follow := { held := keptL, loose := looseC }

/-! ## His colours change -/

def colourPost : Cells := [(0x747, .set [0xFF])]
/-- What a change of his colours writes, and the interruption that follows. -/
def colourW : List (UInt16 × UInt16) := [(0, 0), (0x0E, 0x0E), (0x1D, 0x1D), (0x1E0, 0x1F5), (0x300, 0x33F), (0x747, 0x747), (0x775, 0x775)]
/-- He turns to the slot's own thing again: X is the slot. -/
def colourCase (k : Foe) : Case := ⟨[(8, .set [k.x])], [colourPost]⟩
def flowerHints : String := goingHints ++ "\ntrack 300 301\ntrack 8\n"
theorem flower_ok : passing.crossOk flowerHints .top (.set [Foe.x 5]) 0xD830 0xD84C 0xF5 [(colourW, colourCase 5)] = true := by native_decide
theorem hurt_ok : (foeSlots.all fun k => passing.crossOk flowerHints .top (.set [k.x]) 0xD941 0xD957 0xF5 [(colourW, colourCase k)]) = true := by native_decide
/-- `$F7` is the level of the enemy's own routine, which may end by a jump. -/
def flowerJ : Joint passing := crossJoint passing 0xF7 flower_ok (by decide)
def hurtJ (k : Foe) : Joint passing := crossJoint passing 0xF7 (List.all_eq_true.1 hurt_ok k (mem_foeSlots k)) (by decide)
/-- Only the sixth slot has power-ups. -/
def colourJs (k : Foe) : List (Station passing) := (if k = 5 then [(.opt, flowerJ, loudM)] else []) ++ [(.opt, hurtJ k, loudM)]

/-! ## One turn -/

def footC (k : Foe) : Cells := [(8, .set [k.x])]
/-- What a slot can hold, without fireworks. -/
def kindV (j : Foe) : VS := match gAt passing.G j.kind with
  | .set l => .set (l.filter (· != 0x16))
  | .top => .set []
/-- No fireworks in the slots from `n` on. -/
def coolC (n : Nat) : Cells := (foeSlots.filter (n ≤ ·.val)).map fun j => (j.kind, kindV j)
/-- What is known between any two pieces. -/
def standC : Cells := Idle.early :: bodyC
def slotBox (pc : UInt16) (x : VS) (l : Cells) : Box := { extEntry pc 0xF9 with x := x, cells := sorted (l ++ standC) }
/-- In front of the enemy of slot `k` (`n` = `k`) and behind it (`n` = `k` + 1). -/
def foeBox (k : Foe) (pc : UInt16) (n : Nat) : Box := slotBox pc (.set [k.x]) (footC k ++ coolC n)
def foeHints : String := goingHints ++ "\ntrack 746\ntrack 16 1b\ntrack 12c 131\n"
def foeOk (k : Foe) : Bool := passing.tripOk foeHints (some (0xAF08, [foeBox k 0xAF08 (k.val + 1)])) none quietM (cuts2 (colourJs k)) [foeBox k 0xAF05 k.val] []

def numNext (k : Foe) : UInt16 := if k = 5 then 0xAF10 else 0xAF05
/-- What the number of slot `k` writes, but for the score and the lives. -/
def numW (k : Foe) : List (UInt16 × UInt16) := [(0, 0), (2, 3), (8, 8), (0xFE, 0xFE), (0x110, 0x115), (0x11E, 0x12B), (numT k, numT k), (0x1F1, 0x1F9), (0x200, 0x2FF)]
def scoreW (k : Foe) : List (UInt16 × UInt16) := numW k ++ [(0x133, 0x139), (0x143, 0x143), (0x300, 0x33F), (0x75A, 0x75A), (0x7DD, 0x7E8)]
def thenC (k : Foe) : Cells := if k = 5 then [] else [(8, .set [k.x + 1])]
def numCase (k : Foe) (l : Cells) : Case := ⟨footC k ++ l, [thenC k]⟩
/-- A number that stands still, as behind `EraseEnemyObject`. -/
def haltC (k : Foe) : Cells := [(numT k, .set [0x2B]), (numAt k, .set [0])]
/-- The quiet cases: the number's time is below or above `$2B`, or it stands still there; a new number is behind its first turn at `$2F`. -/
def numCases (k : Foe) : List (List (UInt16 × UInt16) × Case) :=
  [(numW k, numCase k [(numT k, bytes (· < 0x2B))]), (numW k, numCase k [(numT k, bytes fun n => 0x2B < n && n != 0x30)]), (numW k, numCase k (haltC k)),
    (numW k, ⟨footC k ++ [(numT k, .set [0x30])], [(numT k, .set [0x2F, 0x30]) :: thenC k]⟩)]
/-- The points are added to the score, and the time goes on. -/
def movesC (k : Foe) : Cells := [(numT k, .set [0x2B]), (numAt k, bytes (· != 0))]
def scoreCases (k : Foe) : List (List (UInt16 × UInt16) × Case) := [(scoreW k, ⟨footC k ++ movesC k, [(numT k, .set [0x2A]) :: thenC k]⟩)]
def numHints : String := callHints ++ "\npin 12c 131\ntrack 12c 131\ntrack 110 115\ntrack 300 301\n"
def scoreHints : String := endHints ++ "pin 12c 131\ntrack 12c 131\ntrack 110 115\ntrack 300 301\n"
def numOk (hints : String) (k : Foe) (cs : List (List (UInt16 × UInt16) × Case)) : Bool := passing.crossOk hints (.set [k.x]) (.set [k.x + 1]) 0xAF08 (numNext k) 0xF9 cs

#print axioms hurt_ok
end Smb.Level.Play.Bounce
