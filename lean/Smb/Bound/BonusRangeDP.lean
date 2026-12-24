import Smb.Bound.BonusRoom
import Smb.Bound.BonusRangeDPShift

/-!
# The bonus room's range search

A forward search over `tStep bonusMap` from `bonusStart`, one layer per frame. A layer maps a state with its
position's low byte and speed's fraction cleared (`keyOf`) to a box of those two bytes, `[plo, phi] × [flo, fhi]`,
packed in a `UInt32`. A box stands for every state of its key with low bytes in it.

A box's image under an input is cut into pieces on which neither result's low byte wraps (`piece` checks this, and
flags the search as failed if not). By `tStep_shift`, each piece moves as its corner does, so its image is again a
box. Boxes with the same key merge into their hull.

A box is dropped if no state in it can fire the side pipe in the frames left: it can't get far enough right
(`xPruned`, from the speed's ramp, as in `analysis/movement/range_dp.c`), or can't get down to the floor
(`yPruned`, at most `vcap` per frame). A box whose state has fired an event is dropped too; `bad` records a side
pipe or a failed check.

The cuts are only heuristics: soundness rests on `piece`'s check. The work is shared between tasks by the key's hash.
-/

namespace Smb.Goal.BonusDP
open Smb Smb.Movement Smb.Goal.BonusRoom

/-- The cells a box keeps exact: everything but the position's low byte and the speed's fraction. -/
def keyOf (t : T) : T := setLow t 0 0

/-- The inputs on the ground (the timer bit does nothing in `tStep`, and Down with Up acts as Down) and in the air. -/
def gIn : Array In :=
  (([false, true].flatMap fun r => [false, true].flatMap fun l => [false, true].flatMap fun b => [false, true].flatMap fun a =>
    [(false, false), (true, false), (false, true)].map fun (o, d) => (⟨r, l, b, a, o, d, false⟩ : In))).toArray
def aIn : Array In :=
  (([false, true].flatMap fun r => [false, true].flatMap fun l => [false, true].map fun a => (⟨r, l, false, a, false, false, false⟩ : In))).toArray

/-- The most a speed can add to the position in `n` frames: the speed rises at most 2 a frame up to `$28`, and a frame
moves `16 × speed`, or a pixel when a wall pushes. -/
def rampOf (w : UInt8) (n : Nat) : Nat :=
  go (if w < 0x80 then w.toNat else 0) n
where
  go (c : Nat) : Nat → Nat
    | 0 => 0
    | n + 1 => let c' := min (c + 2) 40; max (c' * 16) 256 + go c' n

def T0 : Nat := 110
def need : Nat := 195 * 256
def vcap : Nat := 0x510

abbrev Layer := Std.HashMap T UInt32

@[inline] def pk (a b c d : UInt8) : UInt32 := a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24
@[inline] def b0 (e : UInt32) : UInt8 := e.toUInt8
@[inline] def b1 (e : UInt32) : UInt8 := (e >>> 8).toUInt8
@[inline] def b2 (e : UInt32) : UInt8 := (e >>> 16).toUInt8
@[inline] def b3 (e : UInt32) : UInt8 := (e >>> 24).toUInt8

/-- The hull of two boxes. -/
@[inline] def hull (e n : UInt32) : UInt32 := pk (min (b0 e) (b0 n)) (max (b1 e) (b1 n)) (min (b2 e) (b2 n)) (max (b3 e) (b3 n))

/-- A layer so far, and whether the search failed. -/
structure Acc where
  h : Layer
  bad : Bool

/-- No state of the box can get far enough right in `rt`'s frames. -/
@[inline] def xPruned (rt : Array Nat) (r : T) (phi : UInt8) : Bool :=
  r.pos < 0x3E0000 && (r.pos &&& 0xFFFFFF00).toNat + phi.toNat + rt[r.s.v.toNat]! < need

/-- No state of the box can get down to the floor in `rem` frames. -/
@[inline] def yPruned (rem : Nat) (r : T) : Bool :=
  r.yh == 1 && r.s.y.toNat * 256 + r.s.ysub.toNat + vcap * rem < 176 * 256

@[inline] def addEntry (h : Layer) (k : T) (n : UInt32) : Layer :=
  h.insert k (match h[k]? with
    | none => n
    | some e => hull e n)

/-- Add a box: `r`'s key, with low bytes `[plo, phi] × [flo, fhi]`. -/
@[inline] def addBox (rt : Array Nat) (rem : Nat) (a : Acc) (r : T) (plo phi flo fhi : UInt8) : Acc :=
  let ⟨h, bad⟩ := a
  if r.evt != 0 then ⟨h, bad || r.evt == 1⟩
  else if xPruned rt r phi || yPruned rem r then ⟨h, bad⟩
  else ⟨addEntry h (keyOf r) (pk plo phi flo fhi), bad⟩

/-- One piece, `[p0, p1] × [q0, q1]`, moved as its corner is; `z` when the frame clears the speed's fraction. -/
@[inline] def piece (rt : Array Nat) (rem : Nat) (i : In) (k : T) (p0 p1 q0 q1 : UInt8) (z : Bool) (a : Acc) : Acc :=
  let r := tStep bonusMap i (setLow k p0 q0)
  let lo := r.pos.toUInt8
  let nf := r.s.f
  if lo.toNat + (p1 - p0).toNat > 255 || (!z && nf.toNat + (q1 - q0).toNat > 255) then ⟨a.h, true⟩
  else addBox rt rem a r lo (lo + (p1 - p0)) nf (if z then nf else nf + (q1 - q0))

/-- Cut the position's low bytes where the move, by speed `v`, carries. -/
@[inline] def splitP (rt : Array Nat) (rem : Nat) (i : In) (k : T) (v : UInt8) (p0 p1 q0 q1 : UInt8) (z : Bool) (a : Acc) : Acc :=
  let th : UInt8 := (0 : UInt8) - (v <<< 4)
  if th != 0 && p0 < th && th ≤ p1 then
    piece rt rem i k th p1 q0 q1 z (piece rt rem i k p0 (th - 1) q0 q1 z a)
  else piece rt rem i k p0 p1 q0 q1 z a

/-- The speed after friction, for the cuts. -/
@[inline] def vAt (i : In) (k : T) (q : UInt8) : UInt8 := (s3Of (pre i (setLow k 0 q)) k.coll).v

/-- Where the friction carries, for the cuts: past it the speed's fraction carries, below it not. -/
def fCut (pr : Pre) (coll : UInt8) : Nat :=
  let s2 := pr.s2
  let lo := pr.add.toUInt8
  if s2.st == 0 || pr.lr != 0 then
    let jl := pr.lr &&& coll
    if jl != 0 && jl &&& 1 != 0 || jl == 0 && s2.v != 0 && 0x80 ≤ s2.v then 256 - lo.toNat
    else if jl != 0 || s2.v != 0 then lo.toNat else 1000
  else 1000

/-- A box's image under one input. -/
def stepBox (rt : Array Nat) (rem : Nat) (k : T) (e : UInt32) (a : Acc) (i : In) : Acc :=
  let p0 := b0 e; let p1 := b1 e; let q0 := b2 e; let q1 := b3 e
  if Zc i k.s then splitP rt rem i k (vAt i k q0) p0 p1 q0 q0 true a
  else
    let th := fCut (pre i k) k.coll
    if q0.toNat < th && th ≤ q1.toNat then
      let a := splitP rt rem i k (vAt i k q0) p0 p1 q0 (th.toUInt8 - 1) false a
      splitP rt rem i k (vAt i k th.toUInt8) p0 p1 th.toUInt8 q1 false a
    else splitP rt rem i k (vAt i k q0) p0 p1 q0 q1 false a

/-- A box's image under every input. -/
def stepAll (rt : Array Nat) (rem : Nat) (a : Acc) (k : T) (e : UInt32) : Acc :=
  (if k.s.st == 0 then gIn else aIn).foldl (stepBox rt rem k e) a

/-- The boxes whose key hashes to `c`. -/
def nextChunk (rt : Array Nat) (rem : Nat) (nt c : Nat) (arr : Array (T × UInt32)) : Acc :=
  arr.foldl (fun a ke => if (hash ke.1).toNat % nt == c then stepAll rt rem a ke.1 ke.2 else a) ⟨{}, false⟩

def mergeInto (g h : Layer) : Layer := g.fold (fun h k n => addEntry h k n) h

def mergeAcc (a b : Acc) : Acc := ⟨mergeInto b.h a.h, a.bad || b.bad⟩

/-- The ramp's row for `rem` frames. -/
def rampRow (rem : Nat) : Array Nat := (Array.range 256).map fun w => rampOf w.toUInt8 rem

/-- The next layer, from `nt` tasks. -/
def nextPar (nt : Nat) (rem : Nat) (l : Layer) : Acc :=
  let rt := rampRow rem
  let arr := l.toArray
  let tasks := (List.range nt).map fun c => Task.spawn fun _ => nextChunk rt rem nt c arr
  (tasks.map Task.get).foldl mergeAcc ⟨{}, false⟩

def start : Layer := ({} : Layer).insert (keyOf bonusStart) (pk 0 0 0 0)

/-- The search from frame `f`, with `fuel` frames to go. -/
def runFrom (nt : Nat) : Nat → Nat → Layer → Bool
  | 0, _, _ => true
  | fuel + 1, f, l =>
    let a := nextPar nt (T0 - f - 1) l
    !a.bad && runFrom nt fuel (f + 1) a.h

end Smb.Goal.BonusDP
