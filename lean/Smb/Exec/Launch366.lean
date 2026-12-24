import Smb.Exec.Launch

/-!
# The launch check without the level: every way through 27 frames of Mario's speed cells

`Smb.Exec.Launch` with nothing known of the level: `$1D` is free in every frame (so there is no counter of frames of air)
and `$490` is anything. A state is Mario's speed cells `LX`. A frame is one of:
- his movement does not run: the moving direction may be set from the speed (`stoppedL`), he may be stopped (`v = 0`);
  gain 256 (a pixel);
- the routine with `$1D = 0` (the classes `pads` of `$6FC`, `$783` zero or not) or `$1D ≠ 0` (`$0C` in 0..3), and
  `$490` any: the step sees it only as `$0C & $490`, so it runs over the parts of `$0C` (`colls`). After the routine the
  speed may be zeroed; the gain is `allowL`.

From 40 px at rest, `10240 + 7295 + 339 * 640 < 916 * 256`: frame 366. The greatest gain in 27 frames is within
`goal366`, so the last layer is empty .
-/
namespace Smb.Exec.Launch

/-- What `$0C & $490` can be. -/
def colls (lr : UInt8) : List UInt8 := [0, 1, 2, 3].filter fun c => c &&& lr == c

/-- The routine on the ground, over every class of input. -/
def groundAny (x : LX) : List LX :=
  pads.flatMap fun sb => [0, 1].flatMap fun t => (colls (lrOf sb)).map fun c =>
    stepL x 0 (lrOf sb) 1 (sb &&& 0xC0) t 8 sb c

/-- The routine in the air. -/
def airAny (x : LX) : List LX :=
  [0, 1, 2, 3].flatMap fun lr => (colls lr).map fun c => stepL x 1 lr 1 0 0 8 0 c

/-- A frame without his movement. -/
def idleAny (x : LX) : List (LX × Nat) :=
  [(x, 256), ({ x with v := 0 }, 256), (stoppedL x x.v, 256), (stoppedL x 0, 256)]

/-- Every frame from `x`, with its gain. -/
def succAny (x : LX) : List (LX × Nat) :=
  idleAny x ++ (groundAny x ++ airAny x).flatMap fun y =>
    (stopsOf y.v).map fun w => (stoppedL y w, allowL y.v)

/-! ## The layers and their check, as in `Smb.Exec.Launch` -/

abbrev XLayer := Array (LX × Nat)

/-- The next layer, keeping the largest gain per state and dropping what cannot beat `goal` in the `left` frames after. -/
def nextX (goal left : Nat) (l : XLayer) : XLayer := Id.run do
  let mut h : Std.HashMap LX Nat := {}
  for (s, g) in l do
    for (t, d) in succAny s do
      let q := g + d
      if goal < q + 640 * left then
        match h[t]? with
        | some r => if r < q then h := h.insert t q
        | none => h := h.insert t q
  return h.toArray

/-- Layer `n` is what is left after `n` frames. -/
def layersX (st : XLayer) (goal K : Nat) : Array XLayer := Id.run do
  let mut cur := st
  let mut out := #[cur]
  for n in [0:K] do
    cur := nextX goal (K - n - 1) cur
    out := out.push cur
  return out

def toMapX (l : XLayer) : Std.HashMap LX Nat := l.foldl (fun m e => m.insert e.1 e.2) {}

/-- A step with gain `e.2` from an entry with gain `g` is accounted for in `m`. -/
def stepOkX (goal left : Nat) (m : Std.HashMap LX Nat) (g : Nat) (e : LX × Nat) : Bool :=
  decide (g + e.2 + 640 * left ≤ goal) ||
    match m[e.1]? with
    | some r => decide (g + e.2 ≤ r)
    | none => false

def layerOkX (goal left : Nat) (l next : XLayer) : Bool :=
  let m := toMapX next
  l.all fun e => (succAny e.1).all (stepOkX goal left m e.2)

/-- The whole check, for `K` frames from `st` and the goal `goal`. -/
def verifiedX (st : XLayer) (goal K : Nat) : Bool :=
  let ls := layersX st goal K
  decide (ls[0]! = st) && (List.range K).all (fun i => layerOkX goal (K - i - 1) ls[i]! ls[i+1]!) && ls[K]!.isEmpty

/-! ## The instance -/

def starts366 : XLayer := #[(start.x, 0)]

/-- The most the position may gain in the 27 frames: `916 * 256 - 1 - 40 * 256 - 339 * 640`. -/
def goal366 : Nat := 7295

def frames366 : Nat := 27

end Smb.Exec.Launch
