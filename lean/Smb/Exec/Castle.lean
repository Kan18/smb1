import Smb.Exec.Launch

/-!
# The walk from the flagpole to the castle: every way through Mario's speed cells

`PlayerEndLevel` (`$0E = 5`) holds Right for him: `$0C = 1`, `$0A = 0`, `$6FC = 1`. The running timer `$783` is 0 and he runs into nothing
on his right (bit 0 of `$490`). A state is his speed cells and `k`, how many of his next movements are certainly on the ground (`$1D = 0`);
after them `$1D` is free. `$703` counts only as zero or not (`cut`). In a frame his routine
runs; after it the speed may be zeroed; the gain is `gainL`: 1/16 pixel per unit of speed, and at speed 0 or to the left a pixel
  if `push` (a block on his left may push him) and nothing otherwise.

`castleOk push k mds goal K`: from rest, facing left, with any `$700` and `$703` and `$45` in `mds`, he gains at most `goal` in up to `K` frames.
-/
namespace Smb.Exec.Launch

def cut (x : LX) : LX := { x with rs := if x.rs = 0 then 0 else 1 }

/-- What `$1D` can be, as zero or not. -/
def airs (k : Nat) : List UInt8 := if k = 0 then [0, 1] else [0]

def gainL (push : Bool) (v : UInt8) : Nat := if 0 < forwardL v then forwardL v * 16 else if push then 256 else 0

def castleSucc (push : Bool) (s : LX × Nat) : List ((LX × Nat) × Nat) :=
  (airs s.2).flatMap fun st =>
    let y := stepL s.1 st 1 1 0 0 5 1 1
    (stopsOf y.v).map fun w => ((cut (stoppedL y w), s.2 - 1), gainL push y.v)

abbrev CLayer := Array ((LX × Nat) × Nat)

def castleNext (push : Bool) (l : CLayer) : CLayer := Id.run do
  let mut h : Std.HashMap (LX × Nat) Nat := {}
  for (s, g) in l do
    for (t, d) in castleSucc push s do
      match h[t]? with
      | some r => if r < g + d then h := h.insert t (g + d)
      | none => h := h.insert t (g + d)
  return h.toArray

def castleMap (l : CLayer) : Std.HashMap (LX × Nat) Nat := l.foldl (fun m e => m.insert e.1 e.2) {}

/-- Every step from an entry of `l` is an entry of `next` with at least its gain, and no gain is above `goal`. -/
def castleStep (push : Bool) (goal : Nat) (l next : CLayer) : Bool :=
  let m := castleMap next
  l.all fun e => decide (e.2 ≤ goal) && (castleSucc push e.1).all fun t =>
    match m[t.1]? with
    | some r => decide (e.2 + t.2 ≤ r)
    | none => false

def castleFrom (k : Nat) (mds : List UInt8) (l : CLayer) : Bool :=
  let m := castleMap l
  mds.all fun md => (List.range 256).all fun xa => [0, 1].all fun rs => (m[((⟨0, 0, 2, md, xa.toUInt8, rs⟩ : LX), k)]?).isSome

def castleStarts (k : Nat) (mds : List UInt8) : CLayer :=
  (mds.flatMap fun md => (List.range 256).flatMap fun xa => [0, 1].map fun rs => (((⟨0, 0, 2, md, xa.toUInt8, rs⟩ : LX), k), 0)).toArray

def castleLayers (push : Bool) (k : Nat) (mds : List UInt8) (K : Nat) : Array CLayer := Id.run do
  let mut cur := castleStarts k mds
  let mut out := #[cur]
  for _ in [0:K] do
    cur := castleNext push cur
    out := out.push cur
  return out

def castleOk (push : Bool) (k : Nat) (mds : List UInt8) (goal K : Nat) : Bool :=
  let ls := castleLayers push k mds K
  castleFrom k mds ls[0]! && (List.range K).all (fun i => castleStep push goal ls[i]! ls[i+1]!) && ls[K]!.all fun e => decide (e.2 ≤ goal)

/-- From pixel 3179 with any fraction he is still short of pixel 3267: `3267 * 256 - 1 - (3179 * 256 + 255)`. -/
def castleGoal : Nat := 22272

end Smb.Exec.Launch
