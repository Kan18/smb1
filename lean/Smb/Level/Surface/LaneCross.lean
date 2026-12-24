import Smb.Level.Surface.LaneStep

/-!
# What is run between the start of a frame and the enemies: up to his routine, and his collision

`goOk`: from the pause test to `$B0E9`. `crossOk`: his collision, `$B15A` to `$AEF6`, from each of `tags`: where he is with respect to a goomba's height, and how fast. Behind it `$9F` is as it was, or
0 (he has landed), 1 (his head) or `$FE` (a brick); what is asked for besides is on the right in `tags`.
-/
namespace Smb.Level.Surface.Lanes
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Bed Stride

/-- Around his routine: the return addresses, the buffer. -/
def stackS : Cells := moveStack ++ [(0x1FC, .set [0x10, 0x11, 0x14, 0x15]), (0x340, .set [0]), (0x773, .set [0])]
def hisCells : List UInt16 := [0xB5, 0xCE, 0x9F, 0x433, 0x709, 0x70A, 0x4AD, 0x4AF, 0x3D0, 0x71A, 0x71B, 0x71C, 0x71D]
def nowF : Follow := { held := (more poised).held ++ hisCells }
def nowCells : List UInt16 := startCells ++ hisCells
def goBox : Box := { extEntry 0xB0E9 0xF7 with cells := sorted (modeAll ++ stackS) }
def goOk (A : Area) (st : Cells) (js : List (Station A)) : Bool := A.tripOk Open.headOf (some (0xB0E9, [goBox])) none nowF (cuts2 js) [gateBox st] []
variable (A : Area) (lim : A.limitsOk = true) (tock : A.puts tockCells = true)
def incJs : List (Station A) := [(.must, pauseJoint A lim, nowF), (.gate, incJoint A lim tock, nowF)]
def tickJs : List (Station A) := [(.must, pauseJoint A lim, nowF), (.gate, tickJoint A lim tock, nowF)]

/-! ## The collision -/

def hitV : VS := .set [0, 1, 0xFE]
/-- He has hit something. -/
def hitC : Cells := [(0x9F, hitV)]
/-- `climbC i`, between the pixels `lo` and `hi`. -/
def climbOn (i lo hi : Nat) : Cells := onC lo hi ++ (fcC ++ [(0x433, frac i)])
/-- What is known at `$B15A`, and the cases behind the collision, `$AEF6`. -/
def tags : List (Cells × List Cells) :=
  [(onC 0xA6 0xB0, [nearC, landC]), (onC 0xB0 0xB5 ++ [(0x9F, downV)], [nearC, landC])] ++ farC.map (fun f => (onC 0 0xA6 ++ f, [f])) ++ [(lowNew, [lowNew])] ++
  upC.map (fun u => (u, upC)) ++ farC.map (fun f => ([(0xB5, .set [0]), (0xCE, bytes (0xE0 ≤ ·))] ++ f, [f])) ++ [(onC 0xB0 0xB1, [nearC])]
def landed : Cells := [(0xB5, .set [1]), (0xCE, bytes (0xA0 ≤ ·)), (0x9F, .set [0])]
/-- The frames behind a stomp, below a goomba's top or above it. -/
def lowTag (i : Nat) : Cells × List Cells := (climbOn i (160 - 4 * i) 0xA6, [climbOn i (160 - 4 * i) 0xA6, hitC])
def highTag (i : Nat) : Cells × List Cells := (climbOn i 0xA6 0xB1, [climbOn i 0xA6 0xB1, nearC ++ hitC, landed])
/-- What his collision leaves alone. -/
def crossed : List UInt16 := heldH ++ [0xB5, 0x709, 0x70A, 0x4AD, 0x4AF, 0x3D0]
def crossF : Follow := { held := crossed, loose := [(0x0E, anyV), (0x9F, hitV), (0x433, .set [0])] }
def crossT : String := Open.headOf ++ "\ntrack 9f\ntrack ce\ntrack b5\ntrack 433\n"
def crossOk (A : Area) (p : Cells) (q : Cells × List Cells) : Bool :=
  A.tripOk crossT (some (0xAEF6, q.2.map fun l => { extEntry 0xAEF6 0xF9 with cells := sorted (l ++ bodyC) })) none crossF []
    [{ extEntry 0xB15A 0xF7 with cells := sorted (modeAll ++ (stackS ++ (q.1 ++ p))) }] []

def tagsOk (A : Area) (ps : List Cells) (is : List Nat) : Bool := ps.all fun p => is.all fun i => crossOk A p tags[i]!
/-- The third of the places in `lastS`. -/
def third (i : Nat) : List Cells := [(bandsOf Open.places)[i]!]

/-! For `lowTag` and `highTag` the cases have to be kept apart: a trip joins them where it stops, a stretch does not where it ends. So this ends at `$B15D`, and `leaveOk` is the way from there. -/

def crossW : List (UInt16 × UInt16) := ((List.range 0x800).map Nat.toUInt16).filterMap fun a => if (crossed ++ saved).contains a then none else some (a, a)
def crossR : String := crossT ++ "splitcb 9f 8000 ffff 1 2 fd\n"
/-- The cells that are known in a call of `f`, with `more`. -/
def readsAlso (s f more : String) : String :=
  (((s.splitOn "\n").filter fun l => (l.splitOn " ").take 2 == ["reads", f]).getLastD ("reads " ++ f)) ++ " " ++ more ++ "\n"
def backS : Cells := modeC ++ stackS
def climbCase (p : Cells) (q : Cells × List Cells) : Play.Case := ⟨sorted (modeAll ++ (stackS ++ (q.1 ++ p))), q.2.map (backS ++ ·)⟩
def climbOk (A : Area) (ps : List Cells) (is : List Nat) : Bool :=
  A.passOk [] (crossR ++ readsAlso (A.text ++ crossR) "dc64" "433 709-70a") 0xB15A 0xB15D 0xF7 crossW (ps.flatMap fun p => is.flatMap fun i => [climbCase p (lowTag i), climbCase p (highTag i)])
def leaveF : Follow := { held := crossed ++ [0x9F, 0xCE, 0x433], loose := [(0x0E, anyV)] }
def leaveOk (A : Area) : Bool :=
  A.tripOk Open.headOf (some (0xAEF6, [{ extEntry 0xAEF6 0xF9 with cells := sorted bodyC }])) none leaveF [] [{ extEntry 0xB15D 0xF7 with cells := sorted backS }] []

end Smb.Level.Surface.Lanes
