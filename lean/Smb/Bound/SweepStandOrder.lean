import Smb.Bound.SweepRiseMasks

/-!
# The first frame of control on the exit pipe: the executable check

From `Rise.arrival` with the pause in any state (`standing`): a paused run comes back to `standing`; in a run that is not paused he gains at most 16/256 of a pixel
(`edged`). In particular nothing pushes him by a pixel: nothing solid is beside him. The run is swept in four pieces: to the sound engine, from there to the test
of the pause (`$80F0`), to the enemies (`$AEF6`), and to the end. At the enemies the states that agree in his cells (`alike`) are merged.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

/-- What a pause changes. -/
def pauseCells : Cells := [(0, .set [0, 2, 0xFF]), (1, .set [3, 0x4B, 0x4F]), (0x1F5, .top), (0x1F6, .top), (0x1F7, .top), (0x1F8, .top), (0x1F9, .set [0x9B, 0xAF]),
  (0x1FA, .top), (0x1FB, .top), (0x300, .set [0, 0x0D]), (0x301, .set [0, 0x20]), (0x776, .set [0, 1, 0x80, 0x81])]
def standing : Node := ⟨Rise.arrival.reg, paint Rise.arrival.g pauseCells⟩

/-- The surface with either halfway page, in normal control. -/
def standDoor : AreaDoor := { surfaceDoor with g := paint surfaceDoor.g [(0x0E, .set [8])] }

def halted (n : Node) : Bool := (gAt n.g 0x776).sub (.set [1, 0x81])

/-- The frame counter has gone on, and he is at most 16/256 of a pixel past pixel 2616. -/
def edged (n : Node) : Bool :=
  (gAt n.g 9).sub (.set [0x79]) && (gAt n.g 0x6D).sub (.set [0x0A]) && (gAt n.g 0x71A).sub (.set [0x0A]) && (gAt n.g 0x71C).sub (.set [0]) &&
    ((gAt n.g 0x86).sub (.set [0x36, 0x37]) || (gAt n.g 0x86).sub (.set [0x38]) && (gAt n.g 0x400).sub (.set [0, 0x10]))

/-- A paused run ends in `standing`, another one in `edged`. -/
def stands (m : Mark) : Bool := let n := entry m.node.g; inside n standing || edged n

def headOrd : Order := { playing with pinch := fun pc =>
  if pc == 0x8119 then 7 else if pc == 0x813D then 8 else if pc == 0x8150 then 9 else if pc == 0x8175 then 10 else if pc == 0xAEDC then 11 else steady.pinch pc }

/-- One mask for each value of `a`. -/
def partsAt (a : UInt16) (n : Node) : List Node := match gAt n.g a with
  | .top => [n]
  | .set l => l.map fun v => ⟨n.reg, paint n.g [(a, .set [v])]⟩

def alike (a b : Node) : Bool := a.reg.s == b.reg.s && [0x6D,0x86,0x400,0x1D,0xCE,0x9F,0x33,0x45,0x0C].all fun i => gAt a.g i == gAt b.g i
def merged (l : List Mark) : List Node := l.foldl (fun acc m =>
  if acc.any (alike · m.node) then acc.map fun a => if alike a m.node then combine a m.node else a else m.node :: acc) []

def tailOk (n : Node) : Bool := sweeps stands playing 60000 n

/-- From the test of the pause on. -/
def fromPause (n : Node) : Bool :=
  if halted n then tailOk n else
  let w := run (upto headOrd 0xAEF6) 1000000 n
  let g := merged w.ends
  w.todo.isEmpty && w.ends.all (fun m => quiet m.node.g && g.any (m.node.sub ·)) && g.all fun x => (partsAt 0x33 x).all tailOk

/-- Up to the test of the pause, for the pause state `v`. -/
def standOk (v : UInt8) : Bool :=
  entryOk standing && quiet standing.g && passes (upto steady 0x80E4) 3000 (between 0x808F plainP standing.g) fun m =>
    quiet m.node.g && soundDoor standDoor m.node && passes (upto steady 0x80F0) 20000 (heard standDoor.g m.node.g) fun m' =>
      quiet m'.node.g && (gAt m'.node.g 0x776).sub (.set [0, 1, 0x80, 0x81]) && fromPause ⟨m'.node.reg, paint m'.node.g [(0x776, .set [v])]⟩

end Smb.Bound.Sweep
