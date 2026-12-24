import Smb.Level.Surface.EightWay
import Smb.Level.Surface.PoleFooting

/-!
# His footing at the pole's columns and above the screen

`Crossing.foot_post`: at the pole's columns, if he does not take hold of the pole, the collision is `collided` and his footing is kept (`Step.grounded`; the floor is `Site.under`).
`Crossing.foot_sky`: above the screen the collision leaves `$B5`, and nothing more is asked. Both say what `Crossing.footed` says short of the pole.
`Crossing.post_on`, `Crossing.sky_on`: `post8` and `sky8` with it.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall

variable {r s e : Ram} {c : Plan.Core}

/-- **At the pole's columns.** `al` is what `Hit.free` leaves at the enemies. -/
theorem Crossing.foot_post (x : Crossing r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (p : AtPost c.p.ram) (al : Alike (collided c.p.ram) e) :
    (e 0xB5 = 1 → Grounded e) ∧ e 0xB5 ≤ 1 := by
  have h := x.steered.same
  have si := (f.site m r8 h x.moved p).1
  have page : e 0xB5 = c.p.ram 0xB5 := al.1.trans (collided_other _ (by decide) (by decide) (by decide))
  have g : Step s c.p.ram e := {
    sink := f.sink m r8 h x.moved, moves := f.moves m r8 h, air := f.air h, live := si.live, engine := si.engine, spring := si.spring, dry := si.dry
    floor := Soon.Site.under si, tall := fun i hi => al.2 i (by revert i; decide), page := page }
  exact ⟨g.grounded (f.ground h), by rw [page, p.2]; decide⟩

/-- **Above the screen.** -/
theorem Crossing.foot_sky (z : c.p.ram 0xB5 = 0) (page : e 0xB5 = c.p.ram 0xB5) : (e 0xB5 = 1 → Grounded e) ∧ e 0xB5 ≤ 1 := by
  rw [page, z]; exact ⟨fun k => absurd k (by decide), by decide⟩

/-- **`post8` with his footing.** -/
theorem Crossing.post_on {n : Nat} (x : Crossing r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936)
    (p : AtPost c.p.ram) : Thru late.spec [] c fun d => At8 n r d ∧ (d.p.ram 0x0E = 8 → (d.p.ram 0xB5 = 1 → Grounded d.p.ram) ∧ d.p.ram 0xB5 ≤ 1) :=
  (x.post8 f m r8 w H lo hi p).mono fun _ ⟨a, k⟩ => ⟨a, fun e8 => x.foot_post f m r8 p (k e8)⟩

/-- **`sky8` with his footing.** -/
theorem Crossing.sky_on {n : Nat} (x : Crossing r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936)
    (z : c.p.ram 0xB5 = 0) : Thru late.spec V c fun d => At8 n r d ∧ (d.p.ram 0xB5 = 1 → Grounded d.p.ram) ∧ d.p.ram 0xB5 ≤ 1 :=
  (x.sky8 f m r8 w H lo hi z).mono fun _ ⟨a, k⟩ => ⟨a, foot_sky z k⟩

#print axioms Crossing.post_on
#print axioms Crossing.sky_on
end Smb.Level.Surface.Steer
