import Smb.Bound.BonusFaithDP

/-!
# The bonus room's search as an invariant of the frames

`BonusFaithDP`'s search, changed in two ways so that a handler run can be followed with it. Only what cannot get far enough to the right is
dropped (`xPruned`), not what cannot get down to the floor in time: the first is a fact the cartridge keeps by itself, whatever he touches.
And the search fails (`bad`) if a state it keeps is not in `InPlace` behind the movement: off the screen's edges, below row 207, at speed
128, or with his head at a brick (`fits`).

The module is in the library `Smb`, and not with the proofs in `Smb/Level/Room`, so that the search is compiled for `native_decide`.
-/

namespace Smb.Goal.BonusFaithDP
open Smb Smb.Movement Smb.Goal.BonusRoom Smb.Goal.BonusDP

/-- His head is at a tile of the room that is no air, coin or solid block, on the way up and in time for a bump. -/
@[inline] def brickHead (p : T) : Bool :=
  16 ≤ p.s.y && 128 ≤ p.s.vy && 4 ≤ p.s.y &&& 15 && p.t784 == 0 &&
    (tileAt bonusMap p 8 18 != 0 && !coinT (tileAt bonusMap p 8 18) && !solidT (tileAt bonusMap p 8 18))

/-- Behind the movement he is on the screen, inside its edges, and bumps no brick. -/
@[inline] def fits (p : T) : Bool :=
  p.yh == 1 && p.s.y < 207 && p.s.v != 128 && 1 ≤ p.pixel && p.pixel < 240 && !brickHead p

/-- No state of the box gets to pixel 195 in the frames that are left. Pixel 0 is left out, because the measure of the play files (`pace`) counts
it as pixel 1. -/
@[inline] def lost (rt : Array Nat) (r : T) (phi : UInt8) : Bool := 0x100 ≤ r.pos && xPruned rt r phi

@[inline] def addBoxS (rt : Array Nat) (a : AccM) (r : T) (c : UInt8) (plo phi flo fhi : UInt8) : AccM :=
  let ⟨h, bad⟩ := a
  if r.evt != 0 then ⟨h, bad || r.evt == 1⟩
  else if lost rt r phi then ⟨h, bad⟩
  else ⟨addEntryM h (keyOf r) (pkM (pk plo phi flo fhi) c), bad⟩

/-- One piece, as `BonusDP.piece`. The faithful frame is the model's (mask updated by the foot and side probes), or, if the
head may be at a row-7 coin, also the coin's early return (`cColl (c1 _)`, the head's coin gone). -/
@[inline] def pieceS (rt : Array Nat) (c : UInt8) (i : In) (k : T) (p0 p1 q0 q1 : UInt8) (z : Bool)
    (a : AccM) : AccM :=
  let k0 := setLow k p0 q0
  let pr := preM i k0
  let r := tStep bonusMap i k0
  let lo := r.pos.toUInt8
  let nf := r.s.f
  if !fits pr || lo.toNat + (p1 - p0).toNat > 255 || (!z && nf.toNat + (q1 - q0).toNat > 255) then ⟨a.h, true⟩
  else
    let phi := lo + (p1 - p0)
    let fhi := if z then nf else nf + (q1 - q0)
    let a := addBoxS rt a r (cUpd c pr) lo phi nf fhi
    if headBad c pr then addBoxS rt a (cColl (c1 pr)) (clr c ((pr.pixel + 8) / 16)) lo phi nf fhi else a

@[inline] def splitPS (rt : Array Nat) (c : UInt8) (i : In) (k : T) (v : UInt8) (p0 p1 q0 q1 : UInt8)
    (z : Bool) (a : AccM) : AccM :=
  let th : UInt8 := (0 : UInt8) - (v <<< 4)
  if th != 0 && p0 < th && th ≤ p1 then
    pieceS rt c i k th p1 q0 q1 z (pieceS rt c i k p0 (th - 1) q0 q1 z a)
  else pieceS rt c i k p0 p1 q0 q1 z a

def stepBoxS (rt : Array Nat) (k : T) (e : UInt32) (c : UInt8) (a : AccM) (i : In) : AccM :=
  let p0 := b0 e; let p1 := b1 e; let q0 := b2 e; let q1 := b3 e
  if Zc i k.s then splitPS rt c i k (vAt i k q0) p0 p1 q0 q0 true a
  else
    let th := fCut (pre i k) k.coll
    if q0.toNat < th && th ≤ q1.toNat then
      let a := splitPS rt c i k (vAt i k q0) p0 p1 q0 (th.toUInt8 - 1) false a
      splitPS rt c i k (vAt i k th.toUInt8) p0 p1 th.toUInt8 q1 false a
    else splitPS rt c i k (vAt i k q0) p0 p1 q0 q1 false a

def stepAllS (rt : Array Nat) (a : AccM) (k : T) (v : UInt64) : AccM :=
  (if k.s.st == 0 then gIn else aIn).foldl (stepBoxS rt k (boxOf v) (maskOf v)) a

def nextChunkS (rt : Array Nat) (nt c : Nat) (arr : Array (T × UInt64)) : AccM :=
  arr.foldl (fun a ke => if (hash ke.1).toNat % nt == c then stepAllS rt a ke.1 ke.2 else a) ⟨{}, false⟩

def nextParS (nt : Nat) (rem : Nat) (l : LayerM) : AccM :=
  let rt := rampRow rem
  let arr := l.toArray
  let tasks := (List.range nt).map fun c => Task.spawn fun _ => nextChunkS rt nt c arr
  match tasks.map Task.get with
  | [] => ⟨{}, false⟩
  | a :: as => as.foldl mergeAccM a

/-- The states after `f` frames. -/
def layerS (nt : Nat) : Nat → LayerM
  | 0 => startM
  | f + 1 => (nextParS nt (T0 - f - 1) (layerS nt f)).h

/-- The search from frame `f`, with `fuel` frames to go. -/
def runFromS (nt : Nat) : Nat → Nat → LayerM → Bool
  | 0, _, _ => true
  | fuel + 1, f, l =>
    let a := nextParS nt (T0 - f - 1) l
    !a.bad && runFromS nt fuel (f + 1) a.h

end Smb.Goal.BonusFaithDP
