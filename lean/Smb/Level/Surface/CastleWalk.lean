import Smb.Level.Surface.CastleHold
import Smb.Level.Play.CastleStep

/-!
# The walk behind the pole: his speed and his place, frame by frame

Right is held for him and he starts at rest at pixel `$C6B`, so there are only some ten thousand states of his speed, his pixel and the high digit of `$400` on
the way to pixel `$CC3` (`walkList`, closed under a frame by `walk_closed`, whatever `$1D` does from pixel `$C6D` on). `walkCase` says for one of them what his
routine does from `$B0E9` to `$B14C`: the step `stepX` of the paths, and his place moved by the new speed. S is `$F5` here, one call deeper than in normal
play, so the movement theorems of `Level/Move.lean` do not apply.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play
open Smb.Bound.Opening33 (X stepX stopped)

/-- `$1D` (0 or 2), the low byte of his pixel, the high digit of `$400`, and his speed cells. `x.rs` = 1 stands for `$703` from `$1C` to `$40`: `GetPlayerAnimSpeed` puts `$700` there when it is `$1C` or more. -/
structure Pacer where
  st : Nat
  px : Nat
  nib : Nat
  v : UInt8
  f : UInt8
  face : UInt8
  md : UInt8
  xa : UInt8
  rs : UInt8
deriving DecidableEq, BEq, Hashable, Repr

def Pacer.x (s : Pacer) : X := ⟨s.v, s.f, s.face, s.md, s.xa, s.rs⟩
/-- Behind his movement, with the same `$1D`. -/
def Pacer.moved (s : Pacer) : Pacer :=
  let y := stepX s.x s.st.toUInt8 1 1 0 0 5 1 1
  let q := s.px * 16 + s.nib + y.v.toNat
  ⟨s.st, q / 16, q % 16, y.v, y.f, y.face, y.md, y.xa, if y.rs = 0 then 0 else 1⟩
/-- What the collision may make of `$1D`: he walks off the block at pixel `$C6D`, and lands somewhere behind it. -/
def Pacer.next (s : Pacer) : List Pacer :=
  let t := s.moved
  if t.px < 0x6D then [{ t with st := 0 }] else [{ t with st := 0 }, { t with st := 2 }]

/-- `$700` when he comes off the pole: below `$1C`, below `$21`, or up to `$40`. -/
def animClasses : List (UInt8 × List UInt8) :=
  [(0, (List.range 0x1C).map Nat.toUInt8), (0x1C, (List.range 5).map fun i => (0x1C + i).toUInt8), (0x21, (List.range 0x20).map fun i => (0x21 + i).toUInt8)]
def walkStart : List Pacer := ([1, 2] : List UInt8).flatMap fun md => ([0, 1] : List UInt8).flatMap fun rs => animClasses.flatMap fun a =>
  (List.range 16).map fun n => ⟨0, 0x6B, n, 0, 0, 2, md, a.1, rs⟩

/-- The states of the walk, by layers. -/
def walkFrom : Nat → List Pacer → Std.HashSet Pacer → List Pacer → List Pacer
  | 0, _, _, acc => acc
  | k + 1, layer, seen, acc =>
    let step := layer.foldl (init := (([] : List Pacer), seen, acc)) fun s p =>
      p.next.foldl (init := s) fun (l, seen, acc) t => if t.px ≥ 0xC3 || seen.contains t then (l, seen, acc) else (t :: l, seen.insert t, t :: acc)
    walkFrom k step.1 step.2.1 step.2.2
def walkList : List Pacer := walkFrom 100 walkStart {} []

theorem walk_closed : (let all := Std.HashSet.ofList walkList; (walkStart ++ walkList).all fun s => s.next.all fun t => 0xC3 ≤ t.px || all.contains t) = true := by
  native_decide

/-! ## The table -/

/-- The area keeps `$400` at multiples of 16. -/
def digit (n : Nat) : VS := .set [(16 * n).toUInt8]
def upTo (a b : Nat) : VS := .set ((List.range (b + 1 - a)).map fun i => (a + i).toUInt8)
def walkHints : String := holdHints ++ String.join (["57", "705", "700", "703", "86", "6d", "400", "783", "789", "0", "1", "2", "701", "702"].map fun s =>
  "track " ++ s ++ "\n")

/-- `xa`: what `$700` may be. -/
def Pacer.cells (s : Pacer) (xa : List UInt8) : Cells :=
  [(0x1D, .set [s.st.toUInt8]), (0x33, .set [s.face]), (0x45, .set [s.md]), (0x57, .set [s.v]), (0x705, .set [s.f]), (0x700, .set xa),
    (0x703, if s.rs = 0 then .set [0] else upTo 0x1C 0x40), (0x6D, .set [0x0C]), (0x86, .set [s.px.toUInt8]), (0x400, digit s.nib), (0xB5, .set [1])]
/-- What else his routine needs, with `$1D` = `st`. On the ground he is at `$A0` or `$B0`. -/
def upright (st : Nat) : Cells :=
  [(0xCE, if st = 0 then .set [0xA0, 0xB0] else upTo 0xA0 0xAF), (0x9F, if st = 0 then .set [0] else upTo 0 5), (0x490, .set [0xFF]), (0x70B, .set [0]), (0x723, .set locks),
    (0x74E, .set [1]), (0x783, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4]), (0x70E, .set [0]), (0x704, .set [0])]
/-- Behind it. Of a fall nothing is said here. -/
def upright' (st : Nat) : Cells :=
  [(0x490, .set [0xFF]), (0x783, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4])] ++ if st = 0 then [(0xCE, .set [0xA0, 0xB0]), (0x9F, .set [0])] else []
def walkCase (first : Bool) (s : Pacer) : Cells × Cells :=
  (setAll (s.cells (if first then (animClasses.lookup s.xa).getD [] else [s.xa]) ++ upright s.st ++ autoCells 5 1), s.moved.cells [s.moved.xa] ++ upright' s.st)
def walkRanges : List (UInt16 × UInt16) :=
  [(0, 7), (0x0A, 0x0D), (0x1D, 0x1D), (0x33, 0x33), (0x45, 0x45), (0x57, 0x57), (0x6D, 0x6D), (0x86, 0x86), (0x9F, 0x9F), (0xB5, 0xB5), (0xCE, 0xCE), (0xEB, 0xEB), (0xFF, 0xFF),
    (0x1ED, 0x1F5), (0x400, 0x400), (0x416, 0x416), (0x433, 0x433), (0x450, 0x450), (0x456, 0x456), (0x499, 0x499), (0x6FF, 0x70A), (0x70C, 0x70C), (0x714, 0x714), (0x782, 0x783), (0x789, 0x789)]
def walkOk (first : Bool) (l : List Pacer) : Bool := last.casesOk walkHints 0xB0E9 0xB14C 0xF5 walkRanges (l.map (walkCase first))
/-- The `k`-th of eight parts. -/
def walkPart (k : Nat) : List Pacer := (walkList.zipIdx.filter fun d => d.2 % 8 == k).map (·.1)

end Smb.Level.Surface.Home
