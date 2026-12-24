import Smb.Bound.SweepHalfOrder
import Smb.Bound.SweepDeath
import Smb.Bound.SweepFirstOrder
import Smb.Level.Surface.Last

/-!
# A death anywhere on the surface: the executable checks

The frame of the death under the condition `last` (`near`, and the flagpole may have been touched), once for each value of the other player's halfway page (`$762`), for the pages before
the halfway page and from it on, and for one and two players. And the load from page 0 with `$762` = 5.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play Smb.Level.Surface

/-! ## The frame of the death -/

def downed : Area := muted Surface.last [6]

/-- What is known at `$80E4` besides the area's condition. The time is not up (`$759`). -/
def downCells : Cells := [(0x1FD, .set [0xA5]), (0x1FE, .set [0x57]), (0x1FF, .set [0x80]), (0x0E, .set [6]),
  (0x757, .set [0]), (0x340, .set [0]), (0x773, .set [0]), (0x760, .set [0]), (0x75F, .set [0]), (0x75C, .set [0]), (0x759, .set [0])]

/-- The screen's page is before the halfway page, or not. A value set has at most 128 values, and `PlayerLoseLife` treats 5 by itself. -/
def pages (low : Bool) : List VS :=
  if low then [below 5] else [.set [5], .set (allBytes.filter fun b => 6 ≤ b && b < 128), .set (allBytes.filter fun b => 128 ≤ b)]

/-- The cases: `$762`, the screen's page, and the number of players less one (`$77A`). -/
def downCase (v : UInt8) (g : VS) (p : UInt8) : Cells := [(0x762, .set [v]), (0x71A, g), (0x77A, .set [p])]

/-- The mask at `$80E7`. -/
def downNode (v : UInt8) (g : VS) (p : UInt8) : Node := heard downed.G (paint downed.G (downCase v g p ++ downCells))

/-- A life is lost, the next start is at page `h`, and the other player's halfway page is `o`. The load from page 0 needs more of `$751` than
the one from page 5. -/
def lostG (h o : UInt8) : Global := paint halfG [(0x75B, .set [h]), (0x762, .set [o]), (0x751, .set [0, 7, 0xA])]

/-- The pairs `$75B`, `$762` after the loss of a life. With two players the two change places if the other one still plays. -/
def halves (v : UInt8) (low : Bool) (p : UInt8) : List (UInt8 × UInt8) :=
  let h := if low then 0 else 5
  (h, v) :: if p == 0 then [] else [(v, h)]

/-- The last life is lost: mode 3, task 0, no life (`$75A` is negative), and `$75B`, `$762`, `$77A` are as before. -/
def doneG (v p : UInt8) : Global := paint (downNode v (below 5) p).g (scratch ++ [(0x770, .set [3]), (0x772, .set [0]), (0xFC, .set [0x80]),
  (0x776, .set [0, 0x80]), (0x71A, .top), (0x75A, .set (allBytes.filter fun b => 128 ≤ b)), (0x75B, .set [0]), (0x762, .set [v]), (0x77A, .set [p]), (0x759, .set [0])])

def downEnd (v : UInt8) (low : Bool) (p : UInt8) (m : Mark) : Bool :=
  let e := entry m.node.g
  (halves v low p).any (fun x => e.sub (entry (lostG x.1 x.2))) || e.sub (entry (doneG v p)) || awaits m

def downOk (v : UInt8) (low : Bool) (p : UInt8) : Bool :=
  (pages low).all fun g => (parts (downNode v g p)).all (sweeps (downEnd v low p) dying 60000)

/-! ## The load from page 0 -/

/-- The masks of the load after a death, with 5 in `$762`. -/
def other (n : Node) : Node := ⟨n.reg, paint n.g [(0x762, .set [5])]⟩

/-- `$762` = 0 instead. -/
def other0 (n : Node) : Node := ⟨n.reg, paint n.g [(0x762, .set [0])]⟩

def otherRows : List Ranked := Reload.rows.map fun r => (r.1, other r.2)

/-- As `pays`: at control the state is that of `Restart` and `startLayout`, but for `$762` = 5. -/
def paysOther (rows : List Ranked) (d : Nat) (m : Mark) : Bool :=
  let n := entry m.node.g
  let cost := if m.seen then 2 else 1
  (decide (d ≤ cost) && handed (purse (other0 n)) && eqByte n.g 0x757 0 && exactly n startLayout && eqByte n.g 0x762 5) ||
    (parts n).all fun x => rows.any fun r => decide (d ≤ r.1 + cost) && inside x r.2

def otherOk (r : Ranked) : Bool := loadOk (paysOther otherRows r.1) r.2

/-- The first run, behind the upload. -/
def lostNode (h o : UInt8) : Node :=
  between 0x80C6 regP (paint (lostG h o) ((0x778, .set [0x10, 0x11, 0x14, 0x15]) :: forget [0, 1, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC]))

end Smb.Bound.Sweep
