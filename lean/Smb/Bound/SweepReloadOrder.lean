import Smb.Bound.SweepFresh
import Smb.Bound.SweepClosure

/-!
# Loading the level again: the executable checks

The masks of the handler runs between the loss of a life and the next normal control, with a lower bound on the charges
each still needs (`rank`). A mask is swept in one of three ways:

* most masks from `$8082` to the tail in one sweep (`steady`);
* the first load from `$80C6`, behind the upload, since the buffers of the frame of the death are not known (`firstOrd`);
* the masks in which the game engine runs already in two sweeps, up to the sound engine and behind it (`playing`). The
  sound engine itself is checked with the box solver of the gameplay proofs: a sweep would split too often there.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

def span (a n : Nat) : List UInt16 := (List.range n).map fun i => (a + i).toUInt16

def below (n : Nat) : VS := .set ((List.range n).map Nat.toUInt8)

/-! ## Search orders -/

def soundPins (pc : UInt16) : Nat :=
  let l : List UInt16 := [0x80C6,0x80E4,0xF34E,0xF351,0xF6F5,0xF73A,0xF79E,0xF7BC,0xF81A,0xF86D,0xF357,0xF35D,0xF37D,0x80E7,0x80EA,0x80ED,0x80F0,0x8138,0x8175]
  match l.findIdx? (· == pc) with | some i => i+1 | none => 0

def scoreDigits : Cells := [0x7DC,0x7E2,0x7E8,0x7EE,0x7F4,0x7FA].map fun a => (a, below 10)

/-- The first load. Timers, scores and the random bytes do not matter there. -/
def firstOrd : Order := { randomFree with
  pinch := fun pc => if pc == 0x8FA1 then 25 else if pc == 0x80F0 then 26 else if pc == 0x8138 then 27 else if pc == 0x8175 then 28 else soundPins pc
  memo := fun pc => pc == 0x80F0 || pc == 0x810E || pc == 0x8119 || randomFree.memo pc
  relax := fun s =>
    if s.reg.pc == 0x80F0 then
      ⟨{ s.reg with a := .top, x := .top, y := .top, p := regP }, paint s.g (forget (span 0x780 0x22 ++ span 0x7D7 0x24 ++ [0x747]) ++ scoreDigits)⟩
    else if s.reg.pc == 0x8119 || s.reg.pc == 0x810E then ⟨{ s.reg with a := .top, p := regP }, paint s.g (forget (span 0x780 0x22))⟩
    else randomFree.relax s }

def laterOrd : Order := { randomFree with
  memo := fun pc => pc == 0x8FA1 || pc == 0x8F9E || pc == 0x80F0 || randomFree.memo pc
  relax := fun s =>
    if s.reg.pc == 0x8FA1 then ⟨{ s.reg with a := .top, p := regP }, s.g⟩
    else if s.reg.pc == 0x8F9E then ⟨{ s.reg with a := .top, y := .top, p := regP }, s.g⟩
    else if s.reg.pc == 0x80F0 then ⟨{ s.reg with a := .top, x := .top, y := .top, p := regP }, paint s.g (forget [0x1FA,0x1FB])⟩
    else randomFree.relax s }

/-- The later loads: the pause branch of the sound engine is held back, so that it does not meet the other. -/
def steady : Order := { laterOrd with pinch := fun pc =>
  if pc == 0xF32E then 1 else if pc == 0xF35D then 2 else if pc == 0xF34B then 50 else
  if pc == 0x80E7 then 3 else if pc == 0x80EA then 4 else if pc == 0x80F0 then 6 else 0 }

def enginePins (pc : UInt16) : Nat :=
  let l : List UInt16 := [0xAF2F,0xAF32,0xAF35,0x8F68,0xAF38]
  match l.findIdx? (· == pc) with | some i => i+11 | none => steady.pinch pc

/-- The game engine: one pass for each pause state, and a merge after each of its last calls. -/
def playing : Order := { steady with pinch := fun pc =>
  if pc == 0x81AB then 40 else if pc == 0x8119 then 7 else if pc == 0x813D then 8 else if pc == 0x8150 then 9 else
  if pc == 0x8175 then 10 else enginePins pc }

/-- The frame of the death, behind the sound engine. -/
def dying : Order := { laterOrd with
  memo := fun pc => pc == 0x810E || pc == 0x8119 || pc == 0x81CF || pc == 0x81E5 || laterOrd.memo pc
  relax := fun s =>
    if s.reg.pc == 0x810E || s.reg.pc == 0x8119 then firstOrd.relax s
    else if s.reg.pc == 0x81CF || s.reg.pc == 0x81E5 then ⟨{ s.reg with a := .top, p := regP }, paint s.g (forget (span 0x6E4 15))⟩
    else laterOrd.relax s
  pinch := fun pc => if pc == 0x81AB then 40 else if pc == 0x80E7 then 3 else if pc == 0x80EA then 4 else if pc == 0x80F0 then 6 else if pc == 0x8119 then 7 else if pc == 0x813D then 8 else if pc == 0x8150 then 9 else if pc == 0x8175 then 10 else 0 }

/-! ## A piece of a handler run -/

/-- Sweep up to the instruction at `stop`. The area clear must not be on the way. -/
def upto (ord : Order) (stop : UInt16) : Scan := { ordered ord with
  stop := fun n => n.reg.pc == stop
  good := fun n => gate n && n.reg.pc != 0x90CC && n.reg.pc != 0x8178 }

/-- The processor flags of a handler run during play: interrupts off, decimal mode off. -/
def plainP : VS := .set (allBytes.filter fun p => p &&& 0x3C == 0x24)

/-- A state between two calls of the handler. -/
def between (pc : UInt16) (p : VS) (g : Global) : Node :=
  ⟨{ pc, s := 0xFC, a := .top, x := .top, y := .top, p, cells := [] }, g⟩

/-- The cells the sound engine writes, and its stack. -/
def soundCells : List UInt16 :=
  span 0xF0 16 ++ span 0x1F5 8 ++ span 0x7B0 12 ++ [0x7BD,0x7BE,0x7BF,0x7C0,0x7C1,0x7C4,0x7C5,0x7C6,0x7C7,0x7CA]

/-- What an area says about a cell of the sound engine. For `$7C7` its table row says more than its set of values. -/
def soundSet (g : Global) (a : UInt16) : VS := if a == 0x7C7 then below 50 else gAt g a

/-- Behind the sound engine: its cells are as the area says, the others as before. -/
def heard (area g : Global) : Node :=
  between 0x80E7 regP (paint g (soundCells.map fun a => (a, soundSet area a)))

/-! ## Masks with ranks -/

/-- One mask for each value of `$776`, the pause state. -/
def parts (n : Node) : List Node := match gAt n.g 0x776 with
  | .top => [n]
  | .set l => l.map fun v => ⟨n.reg, paint n.g [(0x776, .set [v])]⟩

/-- Cells that tell most masks apart, looked at first. -/
def telling : List UInt16 := [0x770,0x772,0x73C,0x71E,0x7A0,0x77F,0x776,0x6D4,0x6E0,0x773,0x300,0x340,0x0E,0xFB,0xF4,0x301,0x302,0x303,0x7C6,0xFA]

def inside (a b : Node) : Bool := telling.all (fun i => (gAt a.g i).sub (gAt b.g i)) && a.sub b

/-- A mask, and a lower bound on the charges from it to the next normal control. -/
abbrev Ranked := Nat × Node

/-- The coins of the player who is not on do not matter. The early area bounds them (`$765`), but a second player gets the
coins of the first there, and no bound on these is known. So the test for control looks away. -/
def purse (n : Node) : Node := ⟨n.reg, paint n.g [(0x765, below 21)]⟩

/-- After a handler run from a mask of rank `d`, control is back, with a game timer that has been set, and `d` is paid, or the rest of `d` is left to pay. -/
def pays (rows : List Ranked) (d : Nat) (m : Mark) : Bool :=
  let n := entry m.node.g
  let cost := if m.seen then 2 else 1
  (decide (d ≤ cost) && handed (purse n) && eqByte n.g 0x757 0) || (parts n).all fun x => rows.any fun r => decide (d ≤ r.1 + cost) && inside x r.2

def sweeps (post : Mark → Bool) (ord : Order) (fuel : Nat) (s : Node) : Bool :=
  let r := run (ordered ord) fuel s
  r.todo.isEmpty && r.ends.all back && r.ends.all post

/-- The mask at `$80E4` satisfies the condition of the area `a`. -/
def soundDoor (a : AreaDoor) (s : Node) : Bool :=
  decide (s.g.size ≤ 0x800) && s.reg.pc == 0x80E4 && s.reg.s == 0xFC && s.reg.p.sub plainP &&
  exactly s [(0x770,1),(0x772,3),(0x75F,a.world),(0x75C,a.level),(0x340,0),(0x773,0)] && maskFits s a.g && tiesAll s a.ts

/-- The early area of the gameplay proofs, before control: `$0E` is 0 or 7. And `$765` is anything, see `purse`. -/
def bornDoor : AreaDoor := { earlyDoor with g := paint earlyDoor.g [(0x0E, .set [0,7]), (0x765, .top)] }

def steadyOk (rows : List Ranked) (r : Ranked) : Bool := sweeps (pays rows r.1) steady 60000 r.2

/-- The entry of a handler run, for the masks that are swept in pieces. -/
def entryOk (s : Node) : Bool := frameMask s

def playOk (rows : List Ranked) (r : Ranked) : Bool :=
  entryOk r.2 && quiet r.2.g && passes (upto steady 0x80E4) 3000 (between 0x808F plainP r.2.g) fun m =>
    quiet m.node.g && soundDoor bornDoor m.node && sweeps (pays rows r.1) playing 60000 (heard bornDoor.g m.node.g)

def rowOk (rows : List Ranked) (r : Ranked) : Bool :=
  if eqByte r.2.g 0x772 3 then playOk rows r else steadyOk rows r

end Smb.Bound.Sweep
