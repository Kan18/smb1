import Smb.Bound.SweepRiseMasks

/-!
# What a handler run of the load leaves alone: the executable checks

`stayOk K r`: a handler run from the mask `r`, in a state that has the sets `K`, ends in a state that has them. The digits of the game
timer are followed with this. That a digit stays the same need not be asked for each of its ten values: `digitSet i`, for `i < 5`, holds
the digits whose pair, among the ten pairs of five things, has `i` in it. A digit that stays in all of its sets has not changed.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def digitSet (i : Nat) : VS := .set (((List.range 10).filter fun d => let p := pairs.getD d (9,9); p.1 == i || p.2 == i).map Nat.toUInt8)

def keepsAll (K : Cells) (m : Mark) : Bool := K.all fun d => (gAt (entry m.node.g).g d.1).sub d.2

/-- The mask with these sets. -/
def having (K : Cells) (n : Node) : Node := ⟨n.reg, paint n.g K⟩

def stayOk (K : Cells) (r : Node) : Bool :=
  let r := having K r
  if eqByte r.g 0x772 3 then
    entryOk r && quiet r.g && passes (upto steady 0x80E4) 3000 (between 0x808F plainP r.g) fun m =>
      quiet m.node.g && soundDoor riseDoor m.node && sweeps (keepsAll K) playing 60000 (heard riseDoor.g m.node.g)
  else sweeps (keepsAll K) steady 60000 r

/-- The order of the first run, but the sets of `K` are not widened. -/
def stayOrd (K : Cells) : Order := { roomOrd with
  relax := fun s => let n := roomOrd.relax s; ⟨n.reg, paint n.g (K.map fun d => (d.1, gAt s.g d.1))⟩ }

/-- The first run of the load. -/
def firstStays (K : Cells) : Bool := sweeps (keepsAll K) (tuned (melody silent) (stayOrd K)) 60000 (having K exiting)

/-- He rises, `$0E = 7`. The other masks are those of the load and of the frame in which the entrance is set up. -/
def goesUp (r : Ranked) : Bool := eqByte r.2.g 0x0E 7

/-- The first run and the masks before he rises, for digit cell `a`. -/
def digitStays (a : UInt16) (i : Nat) : Bool :=
  let K : Cells := [(a, digitSet i)]
  firstStays K && (Rise.base.filter fun r => !goesUp r).all fun r => stayOk K r.2

/-- Of the masks in which he rises, `n` from the `k`th on: the task stays 3. -/
def playStays (k n : Nat) : Bool := (((Rise.base.filter goesUp).drop k).take n).all fun r => stayOk [(0x772, .set [3])] r.2

end Smb.Bound.Sweep
