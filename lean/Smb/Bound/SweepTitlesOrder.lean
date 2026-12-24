import Smb.Bound.SweepTitlesMasks
import Smb.Bound.SweepFirstOrder

/-!
# The title and its menu: the executable checks

* `titleOk`: a handler run from a mask ends in the next mask of the load, in the menu, or in a new game. The masks do not tell
  the timer of the demo; it is followed by `clock` (SweepClock).
* `demoOk`: when the clock is at its end, the menu starts the demo, or the title begins again.
* `homeOk`, `newGameOk`: the two handler runs that clear memory, for the title and for a new game.
-/
namespace Smb.Bound.Sweep.Titles
open Smb.Abs

/-- The masks that may follow one with tag `k`. -/
def after (k : Nat) : List Node := (rows.filter fun x => x.1 == 0 || (k != 0 && x.1 == k + 1)).map Prod.snd

def titleOk (x : Nat × Node) : Bool := clockOk (after x.1) news x.2

/-- The tags are small, and the timer of the demo has not run out. -/
def tagOk (x : Nat × Node) : Bool := decide (x.1 ≤ 27) && excludes x.2.g 0x7A2 0

/-- The values with remainder `k` mod 4. -/
def class4 (k : Nat) : VS := .set ((List.range 64).map fun i => (4 * i + k).toUInt8)

/-- `$77F` before a step that lowers `$7A2`. -/
def spent : VS := .set (allBytes.filter fun p => p == 0 || 129 ≤ p)

/-- The last run of the menu before the demo, in class `k`. -/
def lastWait (k : Nat) (r : Node) : Node := ⟨r.reg, paint r.g [(0x7A2, .set [1]), (0x77F, spent), (0x09, class4 k)]⟩

def demoOk (k : Nat) (r : Node) : Bool :=
  sweeps (fun m => (starts.getD k []).any ((entry m.node.g).sub ·) || resets tapeOrd (entry m.node.g)) tapeOrd 60000 (lastWait k r)

/-- The title begins, with the timer of the demo at its start. -/
def begins (m : Mark) : Bool :=
  let e := entry m.node.g
  rows.any (fun x => x.1 == 1 && inside e x.2) && eqByte e.g 0x7A2 24

def homeOk : Bool := sweeps begins (tuned (melody silent) overOrd) 60000 homeNode

def newGameOk (r : Node) : Bool := sweeps (settles First.rows) overOrd 60000 r

/-- The first handler run after power-on finds the menu. -/
def coldOk : Bool := rows.any (fun x => x.1 == 26 && inside cold x.2) && eqByte cold.g 0x7A2 23

theorem home : homeOk = true := by native_decide
theorem news_ok : news.all newGameOk = true := by native_decide
theorem cold_ok : coldOk = true := by native_decide
theorem tags_ok : rows.all tagOk = true := by native_decide

end Smb.Bound.Sweep.Titles
