import Smb.Exec.Play.Move
import Std.Data.HashMap

/-!
# The launch check: every way through Mario's first 31 frames of play, compiled

A compiled copy of `Smb.Bound.Opening33.stepX` and `stopped` (`stepL`, `stoppedL`; `Smb.Level.Play.LaunchStep` proves them
equal), the frames one state allows (`succ`), and a layered check like `Smb.Movement.verified`: the layers are
built with a hash map and not trusted; `layerOk` checks that every step from an entry lands on an entry of the next layer
with at least its gain, or cannot beat the goal even at 640 a frame; the last layer is empty.

A state is Mario's speed cells `($57, $705, $33, $45, $700, $703)` and `a`, the frames of air still certain: 0 on the
ground, `a ≥ 1` in the air with `a - 1` more frames certainly in the air. A frame is one of:
- his routine does not run: nothing changes, but in the air the counter may go down as in a frame of air; gain 0;
- on the ground (`a = 0`), the routine with `$1D = 0`: `$6FC` one of 32 classes (Right, Left, Down, Up for any of bits 3-5,
  B), `$783` zero or not, `$0C` and `$0A` as `PlayerCtrlRoutine` makes them from `$6FC`; `a` stays 0;
- a jump (`a = 0`) or a frame of air (`a ≥ 1`), the routine with `$1D ≠ 0` and any `$0C` in 0..3; after a jump `a = 20`
  (21 frames of air), after air `a - 1`, or 0 or 1 from `a = 1`;
both with `$490 & 3 = 3`, `$74E ≠ 0`, `$0E = 8`. After the routine the speed may be zeroed (screen edge, wall, the rest of
the frame); the gain is `16 forward(v)`, or 256 (a pixel) if he does not move forward.

The numbers: from 40 px at rest, `10240 + 9215 + 336 * 640 < 916 * 256`.
-/
namespace Smb.Exec.Launch
open Smb.Model.Play

/-- Mario's speed cells: `$57 $705 $33 $45 $700 $703`, as `Opening33.X`. -/
structure LX where
  v : UInt8
  f : UInt8
  face : UInt8
  md : UInt8
  xa : UInt8
  rs : UInt8
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A state of the check: the speed cells and the frames of air still certain. -/
structure LS where
  x : LX
  a : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- `Opening33.stepX`, word for word. -/
def stepL (x : LX) (st lr area ab timer engine sb coll : UInt8) : LX :=
  let p := xPhysics ⟨st,x.xa,area,lr,x.md,ab,timer,x.rs,engine,x.face⟩
  let a := animSpeed x.xa sb x.md x.face x.v x.f x.rs
  let g := st = 0
  let v := if g then a.speed else x.v
  let f := if g then a.mf2 else x.f
  let o := imposeFriction lr coll v f p.frLo p.frHi p.maxR p.maxL
  if ¬g ∧ lr = 0 then x else
  ⟨o.speed,o.mf2,if g ∧ lr ≠ 0 then lr else x.face,
    if g then a.movDir else x.md,o.xAbs,if g then a.runSpeed else x.rs⟩

/-- `Opening33.stopped`, word for word. -/
def stoppedL (x : LX) (v : UInt8) : LX :=
  {x with v, md := bif x.v != 0 then (bif x.v &&& 0x80 == 0 then 1 else 2) else x.md}

def forwardL (v : UInt8) : Nat := if v < 128 then v.toNat else 0

/-- What a run of his routine may add to `pace`: `Stride.allow`. -/
def allowL (v : UInt8) : Nat := if 0 < forwardL v then forwardL v * 16 else 256

/-- The classes of `SavedJoypadBits` `$6FC`: bits 0-2 (Right, Left, Down), bit 3 for any of bits 3-5, bit 6 (B). -/
def pads : List UInt8 :=
  (List.range 32).map fun n => let n := n.toUInt8; (n &&& 15) ||| (if n &&& 16 != 0 then 0x40 else 0)

/-- `Left_Right_Buttons` `$0C` on the ground: cleared when Down is held with Left or Right. -/
def lrOf (sb : UInt8) : UInt8 := if sb &&& 4 != 0 && sb &&& 3 != 0 then 0 else sb &&& 3

/-- The routine on the ground, over every class of input. -/
def groundYs (x : LX) : List LX :=
  pads.flatMap fun sb => [stepL x 0 (lrOf sb) 1 (sb &&& 0xC0) 0 8 sb 3, stepL x 0 (lrOf sb) 1 (sb &&& 0xC0) 1 8 sb 3]

/-- The routine in the air (the jump frame included). -/
def airYs (x : LX) : List LX := [0, 1, 2, 3].map fun lr => stepL x 1 lr 1 0 0 8 0 3

/-- The frames of air still certain after a frame of air from `a ≥ 1`. -/
def airAfter (a : Nat) : List Nat := if a = 1 then [0, 1] else [a - 1]

/-- The routine's results from `s`, each with the counters it may leave. -/
def moves (s : LS) : List (LX × List Nat) :=
  if s.a = 0 then (groundYs s.x).map (fun y => (y, [0])) ++ (airYs s.x).map (fun y => (y, [20]))
  else (airYs s.x).map fun y => (y, airAfter s.a)

/-- What the rest of the frame may leave of the speed `v`. -/
def stopsOf (v : UInt8) : List UInt8 := if v = 0 then [0] else [v, 0]

/-- The states after a frame without his routine: nothing changes, but in the air the counter may go down (the frame may
be one with his routine that changed none of the cells such a frame keeps). -/
def idles (s : LS) : List LS := if s.a = 0 then [s] else s :: (airAfter s.a).map fun a => ⟨s.x, a⟩

/-- Every frame from `s`, with its gain: first the frames without his routine. -/
def succ (s : LS) : List (LS × Nat) :=
  (idles s).map (·, 0) ++ (moves s).flatMap fun m =>
    (stopsOf m.1.v).flatMap fun w => m.2.map fun a => (⟨stoppedL m.1 w, a⟩, allowL m.1.v)

/-! ## The layers and their check -/

abbrev Layer := Array (LS × Nat)

/-- The next layer, keeping the largest gain per state and dropping what cannot beat `goal` in the `left` frames after. -/
def nextLayer (goal left : Nat) (l : Layer) : Layer := Id.run do
  let mut h : Std.HashMap LS Nat := {}
  for (s, g) in l do
    for (t, d) in succ s do
      let q := g + d
      if goal < q + 640 * left then
        match h[t]? with
        | some r => if r < q then h := h.insert t q
        | none => h := h.insert t q
  return h.toArray

/-- Layer `n` is what is left after `n` frames. -/
def layers (st : Layer) (goal K : Nat) : Array Layer := Id.run do
  let mut cur := st
  let mut out := #[cur]
  for n in [0:K] do
    cur := nextLayer goal (K - n - 1) cur
    out := out.push cur
  return out

def toMap (l : Layer) : Std.HashMap LS Nat := l.foldl (fun m e => m.insert e.1 e.2) {}

/-- A step with gain `e.2` from an entry with gain `g` is accounted for in `m`. -/
def stepOk (goal left : Nat) (m : Std.HashMap LS Nat) (g : Nat) (e : LS × Nat) : Bool :=
  decide (g + e.2 + 640 * left ≤ goal) ||
    match m[e.1]? with
    | some r => decide (g + e.2 ≤ r)
    | none => false

def layerOk (goal left : Nat) (l next : Layer) : Bool :=
  let m := toMap next
  l.all fun e => (succ e.1).all (stepOk goal left m e.2)

/-- The whole check, for `K` frames from `st` and the goal `goal`. -/
def verified (st : Layer) (goal K : Nat) : Bool :=
  let ls := layers st goal K
  decide (ls.size = K + 1) && decide (ls[0]! = st) &&
    (List.range K).all (fun i => layerOk goal (K - i - 1) ls[i]! ls[i+1]!) && ls[K]!.isEmpty

/-! ## The instance -/

/-- Where play begins: at rest, facing right, moving direction 0, on the ground. -/
def start : LS := ⟨⟨0, 0, 1, 0, 0, 0⟩, 0⟩

def starts : Layer := #[(start, 0)]

/-- The most `pace` may gain in the 31 frames: `234495 - 10240 - 336 * 640`. -/
def goal : Nat := 9215

def frames : Nat := 31

end Smb.Exec.Launch
