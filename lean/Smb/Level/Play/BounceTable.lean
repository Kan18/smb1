import Smb.Level.Play.Across

/-!
# How long a struck block is under way: the tables

Slot `k` (0 or 1) of the block objects: its state `$26+k`, speed `$A8+k`, height `$BE+k`:`$D7+k` and force `$43C+k`. State 1 is a block that bounces, state 2 the pieces of a brick (`$11` and `$12` in the
frame of the strike). `BlockObjectsCore` runs once in every frame that is not paused, also while `$747` stops the enemies.

The speed and the force go through one fixed row of values, whatever the fraction `$41F+k` is. The fraction decides only whether the height gets one more. So a `Spot` is a place in that row, with
the heights that go with it: for a bounce the height within its row of blocks (the bounce ends when that is below 5), for the pieces the lowest height the first one can have by then (they end when
it is at `$F0` or lower on the screen). `spots m` are the spots with at most `m` runs left, `runs m` the runs from there. Nothing here is about one level.
-/
namespace Smb.Level.Play.Bounce
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

abbrev Two := Fin 2
def nth (a : UInt16) (k : Two) : UInt16 := a + k.val.toUInt16

/-- A place in the row, with some heights. `hi` is not looked at in a bounce. -/
structure Spot where
  st : List UInt8
  sp : UInt8
  hi : Option UInt8
  ys : List UInt8
  f : UInt8

def Spot.cells (k : Two) (s : Spot) : Cells :=
  [(nth 0x26 k, .set s.st), (nth 0xA8 k, .set [s.sp])] ++ (s.hi.map fun h => (nth 0xBE k, .set [h])).toList ++ [(nth 0xD7 k, .set s.ys), (nth 0x43C k, .set [s.f])]

/-- One run: from where, with which fractions, and to where; to rest if `to` is empty. -/
structure Run where
  spot : Spot
  fr : List UInt8
  to : Option Spot

def sixteens : List UInt8 := (List.range 16).map fun i => (16 * i).toUInt8
/-- The fractions that carry with the force `f`, or do not. -/
def fracs (f : UInt8) (c : Nat) : List UInt8 := sixteens.filter fun u => decide (256 ≤ u.toNat + f.toNat) == (c == 1)
def carries (f : UInt8) : List Nat := [0, 1].filter fun c => !(fracs f c).isEmpty

/-- What gravity does to the speed and the force: `$50` more, and the speed is at most 8. -/
def pull (v : UInt8 × UInt8) : UInt8 × UInt8 :=
  let f := v.2 + 0x50
  let sp := if 256 ≤ v.2.toNat + 0x50 then v.1 + 1 else v.1
  if (sp - 8) &&& 0x80 = 0 ∧ 0x80 ≤ f then (8, 0) else (sp, f)

/-! ## The bounce -/

/-- The heights with last digit `o`. -/
def lows (o : UInt8) : List UInt8 := (List.range 16).map fun i => (16 * i).toUInt8 + o
/-- The speed and the force after `i` runs, and the last digits the height can have. -/
def bounceAt : Nat → (UInt8 × UInt8) × List UInt8
  | 0 => ((0xFE, 0), [0])
  | i + 1 =>
    let b := bounceAt i
    (pull b.1, ((b.2.flatMap fun o => (carries b.1.2).map fun c => (o + b.1.1 + c.toUInt8) &&& 0xF).filter (5 ≤ ·)).eraseDups)
/-- A bounce takes at most this many runs. -/
def bounceN : Nat := 17
def hop (v : UInt8 × UInt8) (st : List UInt8) (os : List UInt8) : Spot := ⟨st, v.1, none, os.flatMap lows, v.2⟩
def bounceSpots (m : Nat) : List Spot := if m = 0 ∨ bounceN < m then [] else
  let b := bounceAt (bounceN - m); if b.2.isEmpty then [] else [hop b.1 [1, 0x11] b.2]
def bounceRuns (m : Nat) : List Run := if m = 0 ∨ bounceN < m then [] else
  let b := bounceAt (bounceN - m)
  (carries b.1.2).flatMap fun c => [false, true].filterMap fun dead =>
    let next (o : UInt8) : UInt8 := (o + b.1.1 + c.toUInt8) &&& 0xF
    let os := b.2.filter fun o => decide (next o < 5) == dead
    if os.isEmpty then none else some ⟨hop b.1 [1, 0x11] os, fracs b.1.2 c, if dead then none else some (hop (pull b.1) [1] (os.map next))⟩

/-! ## The pieces -/

/-- The speed and the force after `i` runs, and the lowest height (`$BE`:`$D7`) the first piece can have. -/
def pieceAt : Nat → (UInt8 × UInt8) × Nat
  | 0 => ((0xFA, 0), 0x100)
  | i + 1 => let b := pieceAt i; (pull b.1, if b.1.1 < 0x80 then b.2 + b.1.1.toNat else b.2 + b.1.1.toNat - 256)
/-- The pieces take at most this many runs. -/
def pieceN : Nat := 74
def bytesIn (lo hi : Nat) : List UInt8 := ((List.range 256).filter fun n => lo ≤ n && n < hi).map Nat.toUInt8
def fly (v : UInt8 × UInt8) (st : List UInt8) (h : Nat) (ys : List UInt8) : Spot := ⟨st, v.1, some h.toUInt8, ys, v.2⟩
/-- The heights below which they are still under way. Only at the strike `$1F0` is one of them. -/
def lowest (m : Nat) : Nat := if m = pieceN then 0x1F1 else 0x1F0
def pieceSpots (m : Nat) : List Spot := if m = 0 ∨ pieceN < m then [] else
  let b := pieceAt (pieceN - m)
  [0, 1].filterMap fun h =>
    let ys := bytesIn (b.2 - 256 * h) (lowest m - 256 * h)
    if ys.isEmpty then none else some (fly b.1 [2, 0x12] h ys)
def pieceRuns (m : Nat) : List Run := if m = 0 ∨ pieceN < m then [] else
  let b := pieceAt (pieceN - m)
  let go (p : Nat) (c : Nat) : Nat := if b.1.1 < 0x80 then p + b.1.1.toNat + c else p + b.1.1.toNat + c - 256
  [0, 1].flatMap fun h => (carries b.1.2).flatMap fun c => [0, 1].flatMap fun h' => [false, true].filterMap fun dead =>
    let ys := (bytesIn (b.2 - 256 * h) (lowest m - 256 * h)).filter fun y =>
      let p := go (256 * h + y.toNat) c
      p / 256 == h' && decide (0x1F0 ≤ p) == dead
    if ys.isEmpty then none else
      some ⟨fly b.1 [2, 0x12] h ys, fracs b.1.2 c, if dead then none else some (fly (pull b.1) [2] h' (ys.map fun y => (go (256 * h + y.toNat) c).toUInt8))⟩

/-! ## Both -/

def spots (m : Nat) : List Spot := bounceSpots m ++ pieceSpots m
def runs (m : Nat) : List Run := bounceRuns m ++ pieceRuns m
def maxRuns : Nat := pieceN

/-- `t` is one of the places that `s` allows. -/
def Spot.sub (t s : Spot) : Bool := t.st.all s.st.contains && t.sp == s.sp && s.hi.all (fun h => t.hi == some h) && t.ys.all s.ys.contains && t.f == s.f

/-- From every place of `spots m`, with every fraction, there is a run; and each run ends the thing or leads to `spots (m - 1)`. -/
def tablesOk : Bool := (List.range (maxRuns + 2)).all fun m =>
  let js := runs m
  let before := spots (m - 1)
  ((spots m).all fun s => sixteens.all fun u =>
    let us := js.filter fun j => ({ s with ys := [] } : Spot).sub j.spot && j.fr.contains u
    s.ys.all fun y => us.any fun j => j.spot.ys.contains y) &&
  js.all fun j => (j.spot.st == [1, 0x11] || j.spot.st == [2, 0x12]) && j.to.all fun t => before.any t.sub && (t.st == [2] || t.st == [1] && !j.spot.st.contains 2)
theorem tables_ok : tablesOk = true := by native_decide

theorem spots_big {m : Nat} (h : maxRuns < m) : spots m = [] := by
  have a : m = 0 ∨ bounceN < m := .inr (Nat.lt_trans (by decide) h)
  have b : m = 0 ∨ pieceN < m := .inr h
  simp only [spots, bounceSpots, pieceSpots, ite_eq_left a, ite_eq_left b, List.append_nil]

#print axioms spots_big
end Smb.Level.Play.Bounce
