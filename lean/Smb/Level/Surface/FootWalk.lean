import Smb.Level.Surface.FootRun
import Smb.Level.Surface.EightWay

/-!
# His footing over a frame short of the pole

`cross_with`: `cross8`, and the cells `w` are as before the frame; `cross_low`: the cells `low`. `Crossing.soled`: so there is floor under him in front of the collision. `Crossing.footed`: `Strike` at the enemies gives
`Grounded` there. `Crossing.walk_on`: `walk8` with both.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Surface.Falling (Collided Soled Strike behindC runOk strike_foes)

/-- **From the start of a frame to the collision**, or a paused frame; the cells `w` are as they were. -/
theorem cross_with {w : List UInt16} (F : Follows w) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : Fit7 c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (z6 : c.p.ram 0x756 = 0) :
    Thru late.spec [] c fun c' => (Halted c.p.ram c' ∧ c'.p.ram 0x09 = c.p.ram 0x09) ∨ ∃ s, Crossing c.p.ram s c' ∧ ∀ a ∈ w, c'.p.ram a = c.p.ram a := by
  refine (to_routine_with F h hf h2 m (steer_has e8 z z7)).bind fun c1 k => ?_
  rcases k with ⟨k, k9, _⟩ | ⟨k, kt, k9, kl⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) (.inl ⟨k, k9⟩)
  refine (Thru.drop (k.crossing kt k9 (steer_has ((k.same _ (by decide)).trans e8) ((k.same _ (by decide)).trans z) ((k.same _ (by decide)).trans z7))
    ((k.same _ (by decide)).trans z6) (Same.dry k.same (mem_dry m).1) (f.falls k.same) (f.steady m k.same z))).mono fun c2 ⟨x, e⟩ => .inr ⟨c1.p.ram, x, fun a ha => ?_⟩
  have o := F.clear a ha
  exact (e a o.1 o.2.2.1).trans (kl a ha)
/-- The rows at his feet and his head. -/
theorem cross_low {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : Fit7 c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (z6 : c.p.ram 0x756 = 0) :
    Thru late.spec [] c fun c' => (Halted c.p.ram c' ∧ c'.p.ram 0x09 = c.p.ram 0x09) ∨ ∃ s, Crossing c.p.ram s c' ∧ ∀ a ∈ low, c'.p.ram a = c.p.ram a :=
  cross_with low_follows h hf h2 m f e8 z z7 z6

variable {r s e : Ram} {c : Plan.Core}

/-- There is floor under him in front of the collision, and no coin at his head: from pixel 3075 to 3325 in front of the frame. -/
theorem Crossing.soled (x : Crossing r s c) (f : Fit8 r) (m : late.Mem r) (M : Mapping r) (e : ∀ a ∈ low, c.p.ram a = r a) (lo : 787200 ≤ placeR r) (hi : placeR r < 851200) :
    Soled c.p.ram ∧ Falling.Bare c.p.ram := by
  have p := f.moved m x.steered.same x.moved
  exact M.soled e (by omega) (by omega)

/-- **His footing at the enemies**, and that he is not below the screen. -/
theorem Crossing.footed (x : Crossing r s c) (f : Fit7 r) (m : late.Mem r) (r8 : r 0x0E = 8) (S : Strike c.p.ram e) (e8 : e 0x0E = 8) :
    (e 0xB5 = 1 → Grounded e) ∧ e 0xB5 ≤ 1 :=
  have h := x.steered.same
  Soon.Strike.grounded (f.sink m r8 h x.moved) (f.moves m r8 h) (f.air h) S x.eight.1 x.falls.state (by rw [e8]; decide) (fun _ _ => rfl) (f.ground h)

/-- **`walk8` with `Strike` and his footing.** -/
theorem Crossing.walk_on {r s : Ram} {c d : Plan.Core} (x : Crossing r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (lo : 770432 ≤ placeR r)
    (hi : placeR r < 1047936) (p : Short c.p.ram) (nz : c.p.ram 0xB5 ≠ 0) (C : Collided c.p.ram d.p.ram) (S : d.p.ram 0x0E = 8 → Strike c.p.ram d.p.ram) (e8 : d.p.ram 0x0E = 8) :
    How8 r d.p.ram ∧ Strike c.p.ram d.p.ram ∧ (d.p.ram 0xB5 = 1 → Grounded d.p.ram) ∧ d.p.ram 0xB5 ≤ 1 :=
  ⟨x.walk8 f m r8 w lo hi p nz C e8, S e8, x.footed f.toFit7 m r8 (S e8) e8⟩

/-- **From the collision to the enemies, short of the pole**: what `collide_run` says, and in normal control `walk_on`. -/
theorem Crossing.to_foes (ok : runOk = true) (x : Crossing r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (M : Mapping r)
    (k : ∀ a ∈ low, c.p.ram a = r a) (lo : 787200 ≤ placeR r) (hi : placeR r < 851200) (p : Short c.p.ram) (nz : c.p.ram 0xB5 ≠ 0) :
    Thru late.spec V c fun d => (Here 0xAEF6 0xF9 .top d ∧ Has bodyC d.p.ram ∧ (∀ a ∈ saved, d.p.ram a = c.p.ram a) ∧ Collided c.p.ram d.p.ram) ∧
      (d.p.ram 0x0E = 8 → How8 r d.p.ram ∧ Strike c.p.ram d.p.ram ∧ (d.p.ram 0xB5 = 1 → Grounded d.p.ram) ∧ d.p.ram 0xB5 ≤ 1) := by
  obtain ⟨a, b⟩ := x.soled f m M k lo hi
  exact (strike_foes ok x.here (behind_of x.stack x.steer) a b).mono fun d ⟨h, S⟩ => ⟨h, fun e8 => x.walk_on f m r8 w (by omega) (by omega) p nz h.2.2.2 S e8⟩

#print axioms cross_low
#print axioms Crossing.to_foes
end Smb.Level.Surface.Steer
