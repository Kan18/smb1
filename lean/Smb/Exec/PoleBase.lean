import Std.Data.HashSet

/-!
# At the foot of the flagpole: every way through Mario's place and speed

A state is his place `q` in 1/16 pixel, his speed `$57`, whether `$45` is 1, whether `$700` is at least `$19` (then a jump starts with `$9F` = `$FB`), and
where he is: on the floor, coming down at a height of `$A5` or more, or in the first or second frame of a jump off the floor (`f1`, `f2` after a
fast start, `s1`, `s2` after a slow one). `base` is what the collision with the level does to him there. Behind `f2` and `s2` he is higher than `$A5`.

`baseOk`: the states he can get to from places beside the base block, on either side, are a closed set, and none of them has him rise at `$A6` at pixel 3158
or 3159. (At 3176 and 3177 some do: the block can push him out on its right side.)
-/
namespace Smb.Exec.PoleBase

inductive Mode | floor | falls | f1 | f2 | s1 | s2
  deriving DecidableEq, Hashable, Repr, Inhabited

structure St where
  q : Int
  v : UInt8
  right : Bool
  fast : Bool
  mode : Mode
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The speed as a number: 1/16 pixel a frame. -/
def sv (v : UInt8) : Int := if v < 128 then v.toNat else (v.toNat : Int) - 256

def speedOkB (v : UInt8) : Bool := v ≤ 0x28 || 0xD8 ≤ v
/-- What a run of the friction code may make of the speed: 2 more or less, or a cut to a lower maximum. -/
def fricOk (v w : UInt8) : Bool := speedOkB w && (w - v ≤ 2 || v - w ≤ 2 || (w < 128 && v < 128 && 16 ≤ w && w ≤ v) || (128 ≤ w && 128 ≤ v && v ≤ w && w ≤ 0xF0))
def fastV (v : UInt8) : Bool := 25 ≤ v && v ≤ 0xE7

def speeds : List UInt8 := ((List.range 256).map (·.toUInt8)).filter speedOkB
def bools : List Bool := [true, false]

/-- `$45` = 1, behind a run of his routine that ends with speed `v`. -/
def dir (v : UInt8) (r : Bool) : Bool := if v = 0 then r else v < 128

abbrev Sp := UInt8 × Bool × Bool
def airSp (s : St) : List Sp := (s.v, dir s.v s.right, s.fast) :: (speeds.filter (fricOk s.v)).map fun w => (w, dir w s.right, fastV w)
/-- On the ground the friction code always runs, and he may be stopped before it. -/
def groundSp (s : St) : List Sp := (speeds.filter fun w => fricOk s.v w || fricOk 0 w).flatMap fun w => bools.map fun r => (w, dir w r, fastV w)

/-- The push out of a wall: on his right (`true`) or on his left. The place, and whether he is stopped. -/
def push (right : Bool) (v : UInt8) : Int × Bool :=
  if right then (if v < 128 then (-1, true) else (0, false)) else (if v = 0 ∨ 128 < v then (1, true) else (0, false))

/-- He goes on rising: his head is not in the pole. -/
def risesOn (px : Int) (up : Bool) : Bool := up && !(3160 ≤ px && px ≤ 3175)

/-- **The collision** at a height of `$A5` or more, near the pole's base block. `low`: at `$A8` or more, where the side probes meet the block.
`feet`: his feet are in the block's row, that is he is above `$B0`. -/
def base (px : Int) (low feet up : Bool) (v : UInt8) (right : Bool) : Int × Bool :=
  if feet && !risesOn px up && 3156 ≤ px && px ≤ 3180 then push right v
  else if low && 3166 ≤ px && px ≤ 3181 then push false v
  else if low && 3155 ≤ px && px ≤ 3170 then push true v
  else (0, false)

structure Way where
  low : Bool
  feet : Bool
  up : Bool
  to : Mode

def ways (s : St) : List (Sp × Way) :=
  match s.mode with
  | .floor => (groundSp s).map (·, ⟨true, false, false, .floor⟩) ++ (airSp s).map (·, ⟨true, true, true, if s.fast then .f1 else .s1⟩)
  | .falls => (airSp s).flatMap fun p => [(p, ⟨true, true, false, .falls⟩), (p, ⟨false, true, false, .falls⟩), (p, ⟨true, false, false, .floor⟩)]
  | .f1 => (airSp s).map (·, ⟨false, true, true, .f2⟩)
  | .s1 => (airSp s).map (·, ⟨true, true, true, .s2⟩)
  | _ => []

/-- The state behind the collision; `stop`: something else stopped him as well. -/
def after (s : St) (w : Sp × Way) (stop : Bool) : St :=
  let q := s.q + sv w.1.1
  let o := base (q / 16) w.2.low w.2.feet w.2.up w.1.1 w.1.2.1
  ⟨q + 16 * o.1, if o.2 || stop then 0 else w.1.1, w.1.2.1, w.1.2.2, if w.2.up && !risesOn (q / 16) true then .falls else w.2.to⟩

def succ (s : St) : List St :=
  { s with v := 0 } :: { s with v := 0, right := dir s.v s.right } :: { s with right := dir s.v s.right } ::
    (ways s).flatMap fun w => bools.map (after s w)

/-- Beside the base block. -/
def beside (q : Int) : Bool := q < 3156 * 16 || 3181 * 16 ≤ q
/-- States nothing is asked of: beside the block on the floor or coming down; two frames into a jump; in a jump far from it. -/
def loose (s : St) : Bool :=
  match s.mode with
  | .floor | .falls => beside s.q
  | .f2 | .s2 => true
  | _ => s.q < 3150 * 16 || 3187 * 16 ≤ s.q

/-- The places beside the block from which he can come into it. -/
def places : List Int := ((List.range (45 * 16)).map fun n : Nat => (3146 * 16 + n : Int)).filter beside
def seeds : List St := places.flatMap fun q => speeds.flatMap fun v => bools.flatMap fun r => bools.flatMap fun f => [⟨q, v, r, f, .floor⟩, ⟨q, v, r, f, .falls⟩]

def grow : Nat → List St → Std.HashSet St → Std.HashSet St
  | 0, _, h => h
  | n + 1, l, h =>
    if l.isEmpty then h else
    let (next, h) := l.foldl (init := ([], h)) fun a s => (succ s).foldl (init := a) fun (l, h) t =>
      if loose t || h.contains t then (l, h) else (t :: l, h.insert t)
    grow n next h

/-- The closed set. -/
def met : Std.HashSet St := grow 300 seeds (Std.HashSet.ofList seeds)

def inReach (px : Int) : Bool := px == 3158 || px == 3159
/-- One more movement would have him rise at `$A6` with the pole in reach. -/
def low (s : St) : Bool := s.mode == .f1 && (airSp s).any fun p => inReach ((s.q + sv p.1) / 16)

def baseOk : Bool := seeds.all met.contains && met.toList.all fun s => 3146 * 16 ≤ s.q && s.q < 3191 * 16 && !low s && (succ s).all fun t => loose t || met.contains t

end Smb.Exec.PoleBase
