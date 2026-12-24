import Smb.Level.Surface.CastleFloor
import Smb.Level.Surface.CastleWalkStart

/-!
# The walk behind the pole, with the scroll free: cases

When he lands, `PlayerEndLevel` takes the scroll lock off (`$723` = 0, once `$CE` is `$AE` or more), and the screen may move again. So the tables of `CastleWalk` and
`CastleFloor` are run again without asking for `$723`, and say a little more:

* `paceCase`: `$B0E9` to `$B14C`, his speed and place; `$6FF` is the step in pixels.
* `fallCase`: the same stretch for his height: `Fall` is `$CE`, `$9F`, `$433`, and the pull `$70A`.
* `shiftCases`, `countCases`: `$B14C` to `$B15A`, the scroll. It moves the screen by no more than his step, so he does not come nearer to its left edge.
* `standCases`, `stayCases`, `landCases`: `$B15A` to `$B15D`, the collision.

`beside_closed`: he is past pixel `$C6D` before he has fallen 8 pixels.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def noLock (l : Cells) : Cells := l.filter (·.1 != 0x723)

/-! ## Speed and place -/

/-- His step in pixels. -/
def Pacer.gone (s : Pacer) : UInt8 := (s.moved.px - s.px).toUInt8
def paceCase (s : Pacer) : Cells × Cells := (noLock (walkCase false s).1, (0x6FF, .set [s.gone]) :: (walkCase false s).2)
def paceStart (s : Pacer × List UInt8) : Cells × Cells := (noLock (startCase s).1, (0x6FF, .set [s.1.gone]) :: (startCase s).2)
def paceOk (l : List (Cells × Cells)) : Bool := last.casesOk walkHints 0xB0E9 0xB14C 0xF5 walkRanges l

/-! ## Height -/

structure Fall where
  y : UInt8
  w : UInt8
  f : UInt8
  g : UInt8
deriving DecidableEq, BEq, Hashable, Repr

/-- One movement: `$416` may carry or not. -/
def Fall.next (s : Fall) : List Fall :=
  let k := s.f.toNat + s.g.toNat
  let f := (k % 256).toUInt8
  let w := s.w + (if k ≥ 256 then 1 else 0)
  let e : UInt8 × UInt8 := if w ≥ 4 ∧ f ≥ 0x80 then (4, 0) else (w, f)
  [⟨s.y + s.w, e.1, e.2, s.g⟩, ⟨s.y + s.w + 1, e.1, e.2, s.g⟩]
def pulls : List UInt8 := [0, 0x28, 0x60, 0x70, 0x90]
/-- `n` movements behind the block, still above the ground. -/
def layer : Nat → List Fall
  | 0 => pulls.map fun g => ⟨0xA0, 0, 0, g⟩
  | n + 1 => ((layer n).flatMap fun s => s.next.filter fun t => t.y < 0xB0).eraseDups
def fallsFrom : Nat → List Fall → List Fall → List Fall
  | 0, _, acc => acc
  | n + 1, l, acc =>
    let new := ((l.flatMap fun s => s.next.filter fun t => t.y < 0xB0).eraseDups).filter fun t => !acc.contains t
    fallsFrom n new (new ++ acc)
def falls : List Fall := fallsFrom 100 (layer 0) (layer 0)
theorem falls_closed : ((layer 0).all falls.contains && falls.all fun s => decide (s.y < 0xB0) && decide (0xA0 ≤ s.y) && decide (s.w ≤ 4) &&
    s.next.all fun t => falls.contains t || (decide (0xB0 ≤ t.y) && decide (t.y ≤ 0xB4) && decide (t.w ≤ 5))) = true := by native_decide
theorem layers_low : ((List.range 5).all fun n => (layer n).all fun s => falls.contains s && decide (s.y ≤ 0xA7) &&
    s.next.all fun t => n == 4 || (layer (n + 1)).contains t) = true := by native_decide

def fallHints : String := walkHints ++ "track 70a\ntrack 709\n"
/-- What the movement needs of his place, whatever it is. -/
def anywhere : Cells :=
  [(0x33, .set [1, 2]), (0x45, .set [1, 2]), (0x57, upTo 0 0x19), (0x6D, .set [0x0C]), (0xB5, .set [1]), (0x490, .set [0xFF]), (0x70B, .set [0]),
    (0x74E, .set [1]), (0x783, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4]), (0x70E, .set [0]), (0x704, .set [0])]
def fallCase (s : Fall) : Cells × Cells :=
  (setAll (anywhere ++ [(0x1D, .set [2]), (0xCE, .set [s.y]), (0x9F, .set [s.w]), (0x433, .set [s.f]), (0x70A, .set [s.g])] ++ autoCells 5 1),
    [(0xCE, .set (s.next.map (·.y))), (0x9F, .set (s.next.map (·.w)).eraseDups), (0x433, .set (s.next.map (·.f)).eraseDups)])
/-- On the ground his height stays, and so does `$433`. -/
def flatCase (y : UInt8) : Cells × Cells :=
  (setAll (anywhere ++ [(0x1D, .set [0]), (0xCE, .set [y]), (0x9F, .set [0])] ++ autoCells 5 1), [])
/-- The horizontal cells may be anything behind these two tables. -/
def fallRanges : List (UInt16 × UInt16) := walkRanges
def flatRanges : List (UInt16 × UInt16) := walkRanges.filter fun r => ![0x1D, 0x9F, 0xB5, 0xCE, 0x433].contains r.1

/-! ## He is past pixel `$C6D` in time -/

def besideStep (l : List (Pacer × Nat)) : List (Pacer × Nat) :=
  (l.flatMap fun s => (s.1.next.filter fun t => t.px == 0x6D && t.st == 2).map fun t => (t, s.2 + 1)).eraseDups
/-- The states at pixel `$C6D` in the air, with the movements since he left the block. -/
def beside : List (Pacer × Nat) :=
  let l0 := ((walkList.filter fun s => decide (s.px < 0x6D)).flatMap fun s => (s.next.filter fun t => t.px == 0x6D && t.st == 2).map fun t => (t, 0)).eraseDups
  let l1 := besideStep l0
  let l2 := besideStep l1
  let l3 := besideStep l2
  let l4 := besideStep l3
  l0 ++ l1 ++ l2 ++ l3 ++ l4
theorem beside_closed : (let all := Std.HashSet.ofList beside
    (walkList.all fun s => !decide (s.px < 0x6D) || s.next.all fun t => !(t.px == 0x6D && t.st == 2) || all.contains (t, 0)) &&
    beside.all fun s => decide (s.2 ≤ 4) && s.1.next.all fun t => !(t.px == 0x6D && t.st == 2) || (all.contains (t, s.2 + 1) && decide (s.2 + 1 ≤ 4))) = true := by
  native_decide
/-- The states of the walk, as the frames need them. -/
theorem walk_facts : ((walkList ++ startList.map (·.1)).all fun s => decide (0x6B ≤ s.px) && decide (s.px < 0xC3) && decide (s.v ≤ 0x19) && decide (s.moved.v ≤ 0x19) &&
    decide (s.px ≤ s.moved.px) && decide (s.moved.px ≤ s.px + 2) && s.moved.face == 1 && (s.moved.md == 1 || s.moved.md == 2) && (s.md == 1 || s.md == 2) && decide (s.nib < 16) &&
    (decide (0x6C ≤ s.px) || decide (s.moved.px < 0x6D)) && (s.st == 0 || s.st == 2)) = true := by native_decide

/-! ## The scroll -/

/-- `$71A`-`$71D` with the left edge at pixel `n`. -/
def edgeCells (n : Nat) : Cells :=
  [(0x71A, .set [(n / 256).toUInt8]), (0x71C, .set [(n % 256).toUInt8]), (0x71B, .set [((n + 255) / 256).toUInt8]), (0x71D, .set [((n + 255) % 256).toUInt8])]
/-- What decides about the scroll: the lock, `$755`, `$785`, `$6FF`; with the pixels it moves the screen. -/
structure Turn where
  lock : List UInt8
  mid : List UInt8
  side : List UInt8
  step : UInt8
  by_ : Nat
def Turn.cells (t : Turn) : Cells := [(0x723, .set t.lock), (0x755, .set t.mid), (0x785, .set t.side), (0x6FF, .set [t.step])]
def turns : List Turn :=
  [⟨[0], ups 0x50 0xFF, [0], 1, 1⟩, ⟨[0], ups 0x50 0x6F, [0], 2, 1⟩, ⟨[0], ups 0x70 0xFF, [0], 2, 2⟩]
/-- And when it does not. -/
def stills : List Cells := ([0, 1, 2] : List UInt8).flatMap fun d => (fun l => (0x6FF, VS.set [d]) :: l) <$>
  ([[(0x723, .set locks)], [(0x723, .set [0]), (0x755, .set (ups 0 0x4F))], [(0x723, .set [0]), (0x785, .set (ups 1 0xFF))]] ++ if d = 0 then [[(0x723, .set [0])]] else [])
def hisCells (px : List UInt8) : Cells :=
  [(0x6D, .set [0x0C]), (0x86, .set px), (0x33, .set [1]), (0x45, .set [1, 2]), (0x57, upTo 0 0x19), (0xB5, .set [1]), (0x74E, .set [1]), (0x70B, .set [0]), (0x716, .set [0])]
/-- The pixels he may be at, `$22` or more to the right of the edge `n` before his step `d`. -/
def clear (n d : Nat) : List UInt8 := (ups 0x6B 0xC4).filter fun x => decide (n + 0x22 + d ≤ 0xC00 + x.toNat)
def shiftCase (n : Nat) (t : Turn) : Cells × Cells := (setAll (hisCells (clear n t.step.toNat) ++ edgeCells n ++ t.cells ++ autoCells 5 1), edgeCells (n + t.by_))
/-- Left edges with the same pages: the first, and how many. -/
def blocks : List (Nat × Nat) := [(0xBD9, 16), (0xBE9, 16), (0xBF9, 7), (0xC00, 1)] ++ (List.range 11).map fun k => (0xC01 + 16 * k, 16)
def blockCells (b : Nat × Nat) : Cells :=
  let l := (List.range b.2).map (b.1 + ·)
  [(0x71A, .set [(b.1 / 256).toUInt8]), (0x71C, .set (l.map fun n => (n % 256).toUInt8)), (0x71B, .set [((b.1 + 255) / 256).toUInt8]), (0x71D, .set (l.map fun n => ((n + 255) % 256).toUInt8))]
def restCase (b : Nat × Nat) (l : Cells) : Cells × Cells := (setAll (hisCells (clear b.1 0) ++ blockCells b ++ l ++ autoCells 5 1), [])
def countCase (m : Nat) (t : Turn) : Cells × Cells :=
  (setAll (hisCells (ups 0x6B 0xC4) ++ t.cells ++ [(0x73D, .set [m.toUInt8])] ++ autoCells 5 1), [(0x73D, .set [(m + t.by_).toUInt8])])
def shiftRanges : List (UInt16 × UInt16) := edgeRanges ++ [(0x71A, 0x71D), (0x73D, 0x73D), (0x73F, 0x73F), (0x778, 0x778), (0x795, 0x795)]
def countRanges : List (UInt16 × UInt16) := shiftRanges ++ [(0x57, 0x57), (0x6D, 0x6D), (0x86, 0x86)]
/-- The left edge: `$BD9` to `$CA1`. -/
def edges : List Nat := (List.range 201).map (0xBD9 + ·)
theorem edge_blocks : (edges.all fun n => blocks.any fun b => decide (b.1 ≤ n) && decide (n < b.1 + b.2) && (edgeCells n).all fun d =>
    (blockCells b).any fun e => e.1 == d.1 && d.2.sub e.2) = true := by native_decide

/-! ## The collision -/

def footPre (px st : UInt8) (ys fall : List UInt8) : Cells := noLock (setAll (feet [px] st ys fall ++ way ++ autoCells 5 1))
/-- On the block or on the ground. -/
def standCases (px : UInt8) : List (Cells × Cells) :=
  if px < 0x6D then [(footPre px 0 [0xA0] [0], (0x433, .set [0]) :: footed 0 [0xA0] [0])]
  else if px = 0x6D then [] else [(footPre px 0 [0xB0] [0], (0x433, .set [0]) :: footed 0 [0xB0] [0])]
/-- He comes down on the ground. -/
def landCases (px : UInt8) : List (Cells × Cells) :=
  if px < 0x6E then [] else (ups 0xB0 0xB4).map fun y => (footPre px 2 [y] (ups 0 5), (0x433, .set [0]) :: footed 0 [0xB0] [0])
/-- In the air, or off the block: his height and his fall are left alone. -/
def stayCases (px : UInt8) : List (Cells × Cells) :=
  if px < 0x6D then [] else (footPre px 0 [0xA0] [0], [(0x1D, .set [2]), (0x490, .set [0xFF])]) ::
    (ups 0xA0 (if px = 0x6D then 0xA7 else 0xAF)).map fun y => (footPre px 2 [y] (ups 0 5), [(0x1D, .set [2]), (0x490, .set [0xFF])])
def stayRanges : List (UInt16 × UInt16) := footRanges.filter fun r => ![0x0E, 0x9F, 0xB5, 0xCE, 0x433].contains r.1
/-- The `k`-th of eight parts of the pixels. -/
def feetPart (k : Nat) : List UInt8 := (footPixels.zipIdx.filter fun d => d.2 % 8 == k).map (·.1)
def feetOk (l : List UInt8) : Bool :=
  last.casesOk footHints 0xB15A 0xB15D 0xF5 footRanges (l.flatMap fun px => standCases px ++ landCases px) && last.casesOk footHints 0xB15A 0xB15D 0xF5 stayRanges (l.flatMap stayCases)

end Smb.Level.Surface.Home
