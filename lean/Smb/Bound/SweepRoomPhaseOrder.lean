import Smb.Bound.SweepRoomKeepOrder
import Smb.Level.Phase

/-!
# `$77F` in the load of the bonus room: the executable checks

A handler run is cut at `$80F0` and where the code has dealt with `$77F`: at `$810E` it has moved, at `$8119` or `$811B` it has not.
Outside the two cuts no instruction writes it. Between them the run is followed twice: by the sweep of the mask, and by a small one
(`tockOk`) that knows only `$77F` and that no pipe is entered, once for each value. No run from a mask clears the area, so each is one
charge. The masks have ranks of their own here (`phaseRanks`): how many runs that move `$77F` it takes at least to get to control. A run
that does not move it (the pause) has to return into a mask of the same rank or more.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Level

/-- The step from `n` does not write `$77F`. -/
def leaves77F (n : Node) : Bool := writesIn (· != 0x77F) n
/-- And it is not the area clear. -/
def leavesAll (n : Node) : Bool := leaves77F n && n.reg.pc != 0x90CC

def tockStops : List UInt16 := [0x810E, 0x8119, 0x811B]

/-- Why no pipe is entered between the cuts: `$0E` is 0, 7 or 8, or `$772` is 0. -/
def tockCells77F : List Cells := [[(0x75F, .set [0]), (0x75C, .set [0]), (0x0E, .set [0, 7, 8])], [(0x75F, .set [0]), (0x75C, .set [0]), (0x772, .set [0])]]

def tockNode (l : Cells) (v : UInt8) : Node := between 0x80F0 regP (paint (Array.replicate 0x800 .top) (l ++ [(0x77F, .set [v])]))
def tockOk (l : Cells) (v : UInt8) : Bool := passes (halting steady tockStops fun _ => true) 200 (tockNode l v) fun m =>
  quiet m.node.g && (gAt m.node.g 0x77F).sub (.set [if m.node.reg.pc == 0x810E then phaseDown v else v])
def tocksOk : Bool := tockCells77F.all fun l => (List.range 21).all fun i => tockOk l i.toUInt8

def tockDoor (n : Node) : Bool := n.reg.pc == 0x80F0 && n.reg.s == 0xFC && n.reg.p.sub regP &&
  tockCells77F.any fun l => l.all fun c => (gAt n.g c.1).sub c.2

/-- From `$80F0` on, with the order `ord'` in the short stretch. `free`: what is asked of the steps. `went`, `stay`: what is asked of the end if `$77F` has moved, or has not. -/
def tocks (ord' ord : Order) (free : Node → Bool) (went stay : Mark → Bool) (n : Node) : Bool := tockDoor n &&
  passes (halting ord' tockStops fun _ => true) 4000 n fun m =>
    quiet m.node.g && passes (keeping ord free) 60000 m.node fun e => back e && if m.node.reg.pc == 0x810E then went e else stay e

/-- From a node before `$80F0` on. -/
def phases (ord : Order) (free : Node → Bool) (went stay : Mark → Bool) (n : Node) : Bool :=
  passes (halting ord [0x80F0] leaves77F) 60000 n fun m => quiet m.node.g && tocks ord ord free went stay m.node

/-- The end is in masks whose rank is at least `d - k`. -/
def inRank (rows : List Ranked) (d k : Nat) (e : Mark) : Bool :=
  (parts (entry e.node.g)).all fun x => rows.any fun r => decide (d ≤ r.1 + k) && inside x r.2

def rowPhases (rows : List Ranked) (r : Ranked) : Bool :=
  let went (e : Mark) := decide (r.1 ≤ 1) || inRank rows r.1 1 e
  entryOk r.2 && quiet r.2.g &&
  if eqByte r.2.g 0x772 3 then passes (halting steady [0x80E4] leaves77F) 3000 (between 0x808F plainP r.2.g) fun m =>
    quiet m.node.g && soundDoor fallDoor m.node && phases playing leavesAll went (inRank rows r.1 0) (heard fallDoor.g m.node.g)
  else phases steady leavesAll went (inRank rows r.1 0) (between 0x808F plainP r.2.g)

/-- For each mask of `RoomLoad.base`, the least number of runs from it to control that move `$77F`. -/
def phaseRanks : List Nat := [41, 41, 41, 41, 40, 40, 40, 40, 39, 39, 39, 39, 38, 38, 38, 38, 37, 37, 37, 37, 36, 36, 36, 36, 35, 35, 35, 35, 34, 34, 34, 34, 33, 33, 33, 33, 32, 32, 32, 32, 
  31, 31, 31, 31, 30, 30, 30, 30, 29, 29, 29, 29, 28, 28, 28, 28, 27, 27, 27, 27, 26, 26, 26, 26, 25, 25, 25, 25, 24, 24, 24, 24, 23, 23, 23, 23, 22, 22, 22, 22, 
  21, 21, 21, 21, 20, 20, 20, 20, 19, 19, 19, 19, 18, 18, 18, 18, 17, 18, 17, 16, 16, 18, 18, 17, 17, 17, 15, 16, 15, 14, 14, 16, 16, 15, 15, 15, 13, 14, 13, 12, 
  12, 14, 14, 13, 13, 13, 11, 12, 11, 10, 10, 12, 12, 11, 11, 11, 9, 10, 9, 8, 8, 10, 10, 9, 9, 9, 7, 8, 7, 6, 6, 8, 8, 7, 7, 7, 5, 6, 5, 4, 
  4, 6, 6, 5, 5, 5, 3, 4, 3, 2, 2, 4, 4, 3, 3, 3, 1, 2, 1, 2, 2, 1, 1, 1]
def phaseRows (base : List Ranked) : List Ranked := (base.zip phaseRanks).map fun r => (r.2, r.1.2)

/-- The masks from number `i * 23` on, 23 of them. -/
def phasesPart (rows : List Ranked) (i : Nat) : Bool := ((rows.drop (i * 23)).take 23).all (rowPhases rows)

end Smb.Bound.Sweep
