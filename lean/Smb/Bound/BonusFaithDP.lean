import Smb.Bound.BonusRangeDP

/-!
# The bonus room's range search with the row-7 coins

`BonusRangeDP`'s search over `tStep bonusMap`, with each box carrying a 7-bit mask: bit `j` set means the row-7 coin
in column `4 + j` may still be in the buffer. Coins only go, so a mask that keeps a bit it could have cleared is still
sound.

At every piece the search looks at the frame's head probe (`preM`, the state `collideF` sees). If the head isn't at
a row-7 coin the mask may still hold (`headBad`), the faithful step (`BonusBG.tStepF`, coins ending the collision
early) on the live buffer is the model's step (`BonusBG.tStepF_room`), and the mask loses a coin the foot or side probes take (`cUpd`). If it may be, the frame is one of two: the coin is gone (the model's step), or the head takes it and
the collision ends (`cColl (c1 _)`, the mask without it). Both go into the next layer.

Boxes with the same key merge: hull of the fractions and union of the masks.
-/

namespace Smb.Goal.BonusFaithDP
open Smb Smb.Movement Smb.Goal.BonusRoom Smb.Goal.BonusDP

/-- The row offset `tileAt` computes for a sensor `a` pixels below `Y` (`BonusBG.rowN`). -/
def rowN (y : UInt8) (a : Nat) : Nat := (((y.toNat + a) &&& 0xF0) + 0x100 - 0x20) &&& 0xFF

/-- The state `collide` sees on a frame: after the move and the fall. -/
def preM (i : In) (t : T) : T := setPrevA i (tFall (midOf i t))

/-- Whether the mask may still hold the row-7 coin of column `col`. -/
@[inline] def has (c : UInt8) (col : Nat) : Bool := 4 ≤ col && col ≤ 10 && ((c >>> (col - 4).toUInt8) &&& 1) == 1

/-- The mask without column `col`'s coin. -/
@[inline] def clr (c : UInt8) (col : Nat) : UInt8 := c &&& ~~~((1 : UInt8) <<< (col - 4).toUInt8)

/-- The head probe is at a row-7 coin the mask may still hold. -/
@[inline] def headBad (c : UInt8) (p : T) : Bool :=
  p.s.y ≥ 0x10 && rowN p.s.y 0x12 < 0xD0 && rowN p.s.y 0x12 / 16 == 7 && has c ((p.pixel + 8) / 16)

/-- The side probes are in row 7 and both feet are in row 8. In the head's
air/coin corridor a rising frame reaches the sides. A falling frame also
reaches them if the feet land (snapping Y to 128 preserves the side row),
or if both feet are over empty cells. -/
@[inline] def sideWindow (y vy : UInt8) (pixel : Nat) : Bool :=
  128 ≤ y && y ≤ 135 &&
    (0x80 ≤ vy || y ≤ 132 ||
      (bonusMap.tile ((pixel + 3) / 16) 8 == 0 && bonusMap.tile ((pixel + 12) / 16) 8 == 0)) &&
    3 ≤ (pixel + 8) / 16 && (pixel + 8) / 16 ≤ 11

@[inline] def probeUpd (c : UInt8) (L R : Nat) : UInt8 :=
  if has c L then clr c L
  else if (bonusMap.tile L 7 == 0 || coinT (bonusMap.tile L 7)) && has c R then clr c R
  else c

/-- Clear the first possible pickup when every surviving copy of it must be collected. -/
@[inline] def cUpd (c : UInt8) (p : T) : UInt8 :=
  if p.yh != 1 || p.s.y ≥ 0xCF then c else
  if rowN p.s.y 0x20 ≥ 0xD0 || rowN p.s.y 0x20 / 16 != 7 then
    if sideWindow p.s.y p.s.vy p.pixel then probeUpd c ((p.pixel + 2) / 16) ((p.pixel + 13) / 16) else c
  else
  let L := (p.pixel + 3) / 16
  let R := (p.pixel + 0x0C) / 16
  if has c L then clr c L
  else if (bonusMap.tile L 7 == 0 || coinT (bonusMap.tile L 7)) && has c R then clr c R
  else c

/-- A box (`[plo, phi] × [flo, fhi]`, packed as in `BonusRangeDP`) and a mask. -/
@[inline] def pkM (e : UInt32) (c : UInt8) : UInt64 := e.toUInt64 ||| (c.toUInt64 <<< 32)
@[inline] def boxOf (v : UInt64) : UInt32 := v.toUInt32
@[inline] def maskOf (v : UInt64) : UInt8 := (v >>> 32).toUInt8

@[inline] def hullM (e n : UInt64) : UInt64 := pkM (hull (boxOf e) (boxOf n)) (maskOf e ||| maskOf n)

abbrev LayerM := Std.HashMap T UInt64

structure AccM where
  h : LayerM
  bad : Bool

@[inline] def addEntryM (h : LayerM) (k : T) (n : UInt64) : LayerM :=
  h.insert k (match h[k]? with
    | none => n
    | some e => hullM e n)

@[inline] def addBoxM (rt : Array Nat) (rem : Nat) (a : AccM) (r : T) (c : UInt8) (plo phi flo fhi : UInt8) : AccM :=
  let ⟨h, bad⟩ := a
  if r.evt != 0 then ⟨h, bad || r.evt == 1⟩
  else if xPruned rt r phi || yPruned rem r then ⟨h, bad⟩
  else ⟨addEntryM h (keyOf r) (pkM (pk plo phi flo fhi) c), bad⟩

/-- One piece, as `BonusDP.piece`. The faithful frame is the model's (mask updated by the foot and side probes), or, if the
head may be at a row-7 coin, also the coin's early return (`cColl (c1 _)`, the head's coin gone). -/
@[inline] def pieceM (rt : Array Nat) (rem : Nat) (c : UInt8) (i : In) (k : T) (p0 p1 q0 q1 : UInt8) (z : Bool)
    (a : AccM) : AccM :=
  let k0 := setLow k p0 q0
  let pr := preM i k0
  let r := tStep bonusMap i k0
  let lo := r.pos.toUInt8
  let nf := r.s.f
  if lo.toNat + (p1 - p0).toNat > 255 || (!z && nf.toNat + (q1 - q0).toNat > 255) then ⟨a.h, true⟩
  else
    let phi := lo + (p1 - p0)
    let fhi := if z then nf else nf + (q1 - q0)
    let a := addBoxM rt rem a r (cUpd c pr) lo phi nf fhi
    if headBad c pr then addBoxM rt rem a (cColl (c1 pr)) (clr c ((pr.pixel + 8) / 16)) lo phi nf fhi else a

@[inline] def splitPM (rt : Array Nat) (rem : Nat) (c : UInt8) (i : In) (k : T) (v : UInt8) (p0 p1 q0 q1 : UInt8)
    (z : Bool) (a : AccM) : AccM :=
  let th : UInt8 := (0 : UInt8) - (v <<< 4)
  if th != 0 && p0 < th && th ≤ p1 then
    pieceM rt rem c i k th p1 q0 q1 z (pieceM rt rem c i k p0 (th - 1) q0 q1 z a)
  else pieceM rt rem c i k p0 p1 q0 q1 z a

def stepBoxM (rt : Array Nat) (rem : Nat) (k : T) (e : UInt32) (c : UInt8) (a : AccM) (i : In) : AccM :=
  let p0 := b0 e; let p1 := b1 e; let q0 := b2 e; let q1 := b3 e
  if Zc i k.s then splitPM rt rem c i k (vAt i k q0) p0 p1 q0 q0 true a
  else
    let th := fCut (pre i k) k.coll
    if q0.toNat < th && th ≤ q1.toNat then
      let a := splitPM rt rem c i k (vAt i k q0) p0 p1 q0 (th.toUInt8 - 1) false a
      splitPM rt rem c i k (vAt i k th.toUInt8) p0 p1 th.toUInt8 q1 false a
    else splitPM rt rem c i k (vAt i k q0) p0 p1 q0 q1 false a

def stepAllM (rt : Array Nat) (rem : Nat) (a : AccM) (k : T) (v : UInt64) : AccM :=
  (if k.s.st == 0 then gIn else aIn).foldl (stepBoxM rt rem k (boxOf v) (maskOf v)) a

def nextChunkM (rt : Array Nat) (rem : Nat) (nt c : Nat) (arr : Array (T × UInt64)) : AccM :=
  arr.foldl (fun a ke => if (hash ke.1).toNat % nt == c then stepAllM rt rem a ke.1 ke.2 else a) ⟨{}, false⟩

def mergeIntoM (g h : LayerM) : LayerM := g.fold (fun h k n => addEntryM h k n) h

def mergeAccM (a b : AccM) : AccM := ⟨mergeIntoM b.h a.h, a.bad || b.bad⟩

def nextParM (nt : Nat) (rem : Nat) (l : LayerM) : AccM :=
  let rt := rampRow rem
  let arr := l.toArray
  let tasks := (List.range nt).map fun c => Task.spawn fun _ => nextChunkM rt rem nt c arr
  match tasks.map Task.get with
  | [] => ⟨{}, false⟩
  | a :: as => as.foldl mergeAccM a

/-- The entry, every row-7 coin there. -/
def startM : LayerM := ({} : LayerM).insert (keyOf bonusStart) (pkM (pk 0 0 0 0) 0x7F)

/-- The search from frame `f`, with `fuel` frames to go. -/
def runFromM (nt : Nat) : Nat → Nat → LayerM → Bool
  | 0, _, _ => true
  | fuel + 1, f, l =>
    let a := nextParM nt (T0 - f - 1) l
    !a.bad && runFromM nt fuel (f + 1) a.h

end Smb.Goal.BonusFaithDP
