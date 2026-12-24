import Smb.Level.Room.WideFar
import Smb.Level.Play.LaunchUp

/-!
# The first 33 frames in the bonus room, in the air: his speed cells, his place and his height

He comes in at rest at pixel 24. In the air his speed changes by about 0.6 a frame, and his place by just his speed (`plungeAhead`, `plungeBack`): `plungeRows`
lists the speed cells after `i` frames with the least and the greatest place. The check `plunge_table`: while he is at `plungeBrink` (pixel 15 or 16) or
further right, every step of the air leads into the next list; left of it (he has turned to the wall), and after 33 frames, he is `Short` of the side pipe
up to frame 95.
-/
namespace Smb.Level.Room
open Smb.Exec.Launch Smb.Level.Play Smb.Goal.BonusDP

def plungeAhead (v : UInt8) : Nat := if v < 0x80 then v.toNat * 16 else 0
def plungeBack (v : UInt8) : Nat := if v < 0x80 then 0 else (0 - v).toNat * 16

abbrev PlungeRow := LX × Nat × Nat

def airSteps (x : LX) : List LX := (airAny x).map fun y => stoppedL y y.v

def plungeNext (l : List PlungeRow) : List PlungeRow :=
  (l.foldl (fun h e => (airSteps e.1).foldl (fun h y =>
    let a := e.2.1 - plungeBack y.v
    let b := e.2.2 + plungeAhead y.v
    match h[y]? with
    | some (a', b') => h.insert y (min a a', max b b')
    | none => h.insert y (a, b)) h) ({} : Std.HashMap LX (Nat × Nat))).toList

def plungeLists : Nat → List PlungeRow → List (List PlungeRow)
  | 0, l => [l]
  | n + 1, l => l :: plungeLists n (plungeNext l)
def plungeTable : Array (List PlungeRow) := (plungeLists 33 [(⟨0, 0, 1, 0, 0, 0⟩, 6144, 6144)]).toArray
def plungeRows (i : Nat) : List PlungeRow := plungeTable[i]!

def shortTo (n : Nat) (v : UInt8) (p : Nat) : Bool := (List.range (n + 1)).all fun rem => decide (p + rampOf v rem < need)

/-- From this place on (1/256 pixel) the next frame of the fall is followed: he does not get to the wall in it (pixel 14). -/
def plungeBrink (i : Nat) : Nat := if i ≤ 15 then 3900 else 4096

def rowOk (i : Nat) (next : List PlungeRow) (e : PlungeRow) : Bool :=
  decide (e.2.2 < 48 * 256) && (decide (plungeBrink i ≤ e.2.1) || shortTo (95 - i) e.1.v (plungeBrink i - 1)) &&
    (airSteps e.1).all fun y => decide (3584 + plungeBack y.v ≤ plungeBrink i) && next.any fun f => f.1 == y && decide (f.2.1 ≤ e.2.1 - plungeBack y.v) && decide (e.2.2 + plungeAhead y.v ≤ f.2.2)

def plungeTableOk : Bool :=
  (List.range 33).all (fun i => (plungeRows i).all (rowOk i (plungeRows (i + 1)))) &&
    (plungeRows 33).all (fun e => shortTo 62 e.1.v e.2.2 && decide (e.2.2 < 48 * 256)) &&
    (plungeRows 0).any (fun e => e.1 == ⟨0, 0, 1, 0, 0, 0⟩ && decide (e.2.1 ≤ 6144) && decide (6144 ≤ e.2.2))

theorem plunge_table : plungeTableOk = true := by native_decide

/-- After `i` frames of the fall: speed cells `x`, place `p`. -/
def Within33 (i : Nat) (x : LX) (p : Nat) : Prop := ∃ e ∈ plungeRows i, e.1 = x ∧ e.2.1 ≤ p ∧ p ≤ e.2.2

theorem table_parts : (∀ i, i < 33 → ∀ e ∈ plungeRows i, rowOk i (plungeRows (i + 1)) e = true) ∧
    (∀ e ∈ plungeRows 33, shortTo 62 e.1.v e.2.2 = true ∧ e.2.2 < 48 * 256) ∧ Within33 0 ⟨0, 0, 1, 0, 0, 0⟩ 6144 := by
  have h := plunge_table
  unfold plungeTableOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, e, he, ⟨e1, e2⟩, e3⟩ := h
  exact ⟨h1, h2, e, he, e1, e2, e3⟩

theorem shortTo_iff {n : Nat} {v : UInt8} {p q rem : Nat} (h : shortTo n v p = true) (hr : rem ≤ n) (hq : q ≤ p) : Short rem v q := by
  unfold shortTo at h
  have := of_decide_eq_true (List.all_eq_true.1 h rem (List.mem_range.2 (by omega)))
  unfold Short; omega

theorem Within33.below {i p : Nat} {x : LX} (h : Within33 i x p) (hi : i ≤ 33) : p < 48 * 256 := by
  obtain ⟨e, he, _, _, le⟩ := h
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · have k := table_parts.1 i lt e he
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at k
    have := k.1.1; omega
  · have := (table_parts.2.1 e he).2; omega

/-- Left of pixel 16, or after the 33 frames, he is too far to the left. -/
theorem Within33.short {i p rem : Nat} {x : LX} (h : Within33 i x p) (hi : i ≤ 33) (out : p < plungeBrink i ∨ i = 33) (hr : rem + i ≤ 95) : Short rem x.v p := by
  obtain ⟨e, he, rfl, ge, le⟩ := h
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · have k := table_parts.1 i lt e he
    simp only [rowOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k
    have p16 := out.resolve_right (by omega)
    exact shortTo_iff (k.1.2.resolve_left (by omega)) (by omega) (by omega)
  · exact shortTo_iff (table_parts.2.1 e he).1 (by omega) le

/-- One step in the air. -/
theorem Within33.next {i p p' : Nat} {x y : LX} (h : Within33 i x p) (hi : i < 33) (hy : y ∈ airSteps x) (hp : p' + plungeBack y.v = p + plungeAhead y.v) :
    Within33 (i + 1) y p' ∧ 3584 + plungeBack y.v ≤ plungeBrink i := by
  obtain ⟨e, he, rfl, ge, le⟩ := h
  have k := table_parts.1 i hi e he
  simp only [rowOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at k
  obtain ⟨b, f, hf, ⟨rfl, f1⟩, f2⟩ := k.2 y hy
  exact ⟨⟨f, hf, rfl, by omega, by omega⟩, b⟩

/-! ## His height -/

/-- His height and vertical speed after `i` frames of the fall. -/
def plungeAir : Nat → AirS
  | 0 => ⟨cat 48 104, cat 2 88, 40, 40⟩
  | i + 1 => airMove (plungeAir i) true

theorem plungeAir_ok : ∀ i, i ≤ 33 → 0x3000 ≤ (plungeAir i).p ∧ (plungeAir i).p < 0xB000 ∧ (plungeAir i).w < 0x8000 ∧ airHigh (plungeAir i) = true := by native_decide

#print axioms Within33.short
#print axioms Within33.next
end Smb.Level.Room
