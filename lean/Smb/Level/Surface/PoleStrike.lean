import Smb.Level.Surface.SoleTrip
import Smb.Level.Surface.PoleTread

/-!
# His footing over one frame, from the ROM's collision

`Tread` (what carries `Grounded`) asks two things of the collision: his height only gets smaller, and down in the floor he lands. The first is true of any run through `collides`
(`collides_place`), the second is `sole_run`. `strike_run` is one run from `$B15A` to `$B15D` with both: from `sole_run` if his feet are in the floor, else from the run that is known for
all places. `Strike.grounded`: a frame keeps `Grounded`, with or without a stomp behind the collision. Of the map: row 11, and no coin in rows 9 and 10.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- What is known of one collision, from `$B15A` (`q`) to `$B15D` (`e`), unless he holds the pole. -/
structure Strike (q e : Ram) : Prop where
  low : Lower q e ∨ e 0x0E = 4
  sunk : Sunk q → Settled q e ∨ e 0x0E = 4

/-- A run from `$B15A` to `$B15D` through the stations `js`. -/
def Runs (js : List Stop) (r : Ram) (d : Plan.Core) : Prop :=
  Here 0xB15D 0xF7 .top d ∧ Has (homeC ++ bodyC) d.p.ram ∧ (∀ a ∈ saved, d.p.ram a = r a) ∧ Trip false true flying js r d.p.ram

/-- **He lands if his feet are in the floor**, in a run through any list `js` that has the stations of `sole_run`; elsewhere the run is the premise's. -/
theorem strike_run {js : List Stop} (into : Into soleWay js) {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (b : Has (homeC ++ bodyC) c.p.ram) (f : Soled c.p.ram)
    (n : Bare c.p.ram) (any : ¬ Sunk c.p.ram → Thru late.spec V c (Runs js c.p.ram)) :
    Thru late.spec V c fun d => Runs js c.p.ram d ∧ (Sunk c.p.ram → Settled c.p.ram d.p.ram ∨ d.p.ram 0x0E = 4) := by
  by_cases s : Sunk c.p.ram
  · exact (sole_run h b f n s).mono fun d ⟨h1, h2, h3, k, t⟩ => ⟨⟨h1, h2, h3, Trip.into into t⟩, fun _ => k⟩
  · exact (any s).mono fun d k => ⟨k, fun s' => absurd s' s⟩

/-- **The same for `collides`**, with `Strike`. -/
theorem strike_collides {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (b : Has (homeC ++ bodyC) c.p.ram) (f : Soled c.p.ram) (n : Bare c.p.ram)
    (any : ¬ Sunk c.p.ram → Thru late.spec V c (Runs (effs2 collides) c.p.ram)) :
    Thru late.spec V c fun d => Runs (effs2 collides) c.p.ram d ∧ Strike c.p.ram d.p.ram :=
  (strike_run sole_into h b f n any).mono fun _ ⟨k, s⟩ => ⟨k, (collides_place k.2.2.2).imp_left And.left, s⟩

#print axioms strike_collides
end Smb.Level.Surface.Falling

namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (Airy Strike)

variable {r q e r' : Ram}

/-- `r`: his routine begins; `q`, `e`: in front of the collision and behind it; `r'`: his routine in the next frame. What comes between may change his speed (a stomp). -/
theorem Tread.of_strike (sink : Sink r q) (moves : r 0xB5 = 1 → Moves r) (air : Airy r) (g : Strike q e) (engine : q 0x0E = 8)
    (state : q 0x1D = 0 ∨ q 0x1D = 1 ∨ q 0x1D = 2) (off : e 0x0E ≠ 4) (same : ∀ i ∈ ([0x1D, 0xCE, 0xB5, 0x416] : List UInt16), r' i = e i) : Tread r q r' where
  sink := sink
  moves := moves
  air := air
  low := by
    obtain ⟨a, b, c⟩ := g.low.resolve_right off
    exact ⟨(same _ (by decide)).trans a, (same _ (by decide)).trans b, by rw [same _ (by decide)]; exact c⟩
  floor := fun one lo hi down => by
    have k := (g.sunk ⟨engine, one, state, lo, hi, down⟩).resolve_right off
    exact ⟨(same _ (by decide)).trans k.stands, (same _ (by decide)).trans k.height⟩

/-- **His footing behind the frame**: `Grounded` on the screen, and `$B5` ≤ 1. -/
theorem Strike.grounded (sink : Sink r q) (moves : r 0xB5 = 1 → Moves r) (air : Airy r) (g : Strike q e) (engine : q 0x0E = 8)
    (state : q 0x1D = 0 ∨ q 0x1D = 1 ∨ q 0x1D = 2) (off : e 0x0E ≠ 4) (same : ∀ i ∈ ([0x1D, 0xCE, 0xB5, 0x416] : List UInt16), r' i = e i)
    (h : r 0xB5 = 1 → Grounded r) : (r' 0xB5 = 1 → Grounded r') ∧ r' 0xB5 ≤ 1 :=
  have t := Tread.of_strike sink moves air g engine state off same
  ⟨t.grounded h, t.page⟩

#print axioms Strike.grounded
end Smb.Level.Surface.Soon
