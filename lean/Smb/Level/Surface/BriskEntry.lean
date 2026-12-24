import Smb.Level.Surface.PulledTick

/-!
# The entry: `Coming` when he passes pixel 3009.5

`coming_enters`: who has jumped is `Coming` anywhere from pixel 3009.5 to 3018.5, from `Airy` and `Rove` alone: he stands, or he is `Strong`, or he is `Strong` or on the floor within 50 movements
(`FrontOf.within_low`). Nothing is asked of how he rises (`Rove.lifted` is not used).

`comes_behind`: a tick from a state that is `Pulled` ends `Pulled`; and from pixel 3009.5 on it ends `Coming`, or he has not jumped since the area began (`Fresh`). `far_comes` is that with the premises
of `far_near`. That a `Fresh` Mario does not get there is not proved.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon
open Smb.Level.Surface.Falling (Airy)
open Smb.Bound.SpeedLink (hc)

variable {r : Ram} {c c' : Plan.Core} {n m : Nat}

/-- **The entry**, for a Mario of any size. -/
theorem coming_enters (A : Airy r) (R : Rove r) (j : Jumped r) (hi : placeR r < 772736) : Coming r := by
  refine coming_of A j (fun o _ st => ?_) fun _ _ _ _ _ => .inl (by omega)
  by_cases p : (airOf r).p ≤ 0x9700
  · exact .inl (.strong st (.high j p))
  · exact .inr ⟨st, 50, FrontOf.within_low (a := airOf r) j (UInt16.le_of_lt (UInt16.not_le.1 p)) ((R.grounded o).air st), by omega⟩

/-- **Behind any tick**: `S'` and `R'` are what `far_near`, `rover_tick` and the like say of a tick that goes on or is paused. -/
theorem comes_behind (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (H : Herd n n c.p.ram) (P : Pulled c.p.ram) (t : Tick oneOne c m c')
    (S' : Falling.Sound c'.p.ram) (R' : Rove c'.p.ram) (hi : placeR c'.p.ram < 772736) :
    Pulled c'.p.ram ∧ (Jumped c.p.ram → Coming c'.p.ram) ∧ (Coming c'.p.ram ∨ Fresh c'.p.ram) := by
  have k := pulled_tick hn E S H m c' t S'.play.mode
  have go (j : Jumped c'.p.ram) : Coming c'.p.ram := coming_enters S'.aloft.toAiry R' j hi
  exact ⟨k.pulled P, fun j => go (k.jumped j), (k.pulled P).imp go id⟩

/-- **`far_near` with the entry**: a tick that begins left of pixel 3009.5. -/
theorem far_comes (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram) (P : Pulled c.p.ram)
    (M : Mapping c.p.ram) (seen : Stride.shown (hc c.p.ram) = true) (hi : placeR c.p.ram < 770432) (drawn : 749952 ≤ placeR c.p.ram → 2704 ≤ Scroll.screen c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ NextF n c c' ∧
      (c'.p.ram 0x0E = 8 → Pulled c'.p.ram ∧ (Jumped c.p.ram → Coming c'.p.ram) ∧ (Coming c'.p.ram ∨ Fresh c'.p.ram)) := by
  have t := far_near hn E S f H v M seen hi drawn
  refine ⟨t.1, fun m c' y => ?_⟩
  obtain ⟨a, b, N⟩ := t.2 m c' y
  refine ⟨a, b, N, fun e8 => ?_⟩
  cases N with
  | paused so ro same _ => exact comes_behind hn E S H P y so ro (by rw [place_same same.alike.2]; omega)
  | goes so ro _ _ _ high => exact comes_behind hn E S H P y so ro (by omega)
  | hurt _ o => exact absurd e8 o.ne
  | leaves _ o => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))
  | holds _ o _ => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))

#print axioms coming_enters
#print axioms far_comes
end Smb.Level.Surface.Steer
