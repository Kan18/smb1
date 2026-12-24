import Smb.Level.Surface.ApproachWide
import Smb.Level.Surface.SmallWalkHead
import Smb.Level.Surface.SmallWalkTail
import Smb.Level.Surface.SmallNearHead
import Smb.Level.Surface.SmallNearTail
import Smb.Level.Play.SmallFrame

/-!
# A Mario who was hurt on the way from the exit pipe is small

`small_lasts`: `$756` = 0 is a mark that `approach_ways` can carry (`Lasting`).
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Room Smb.Exec.Launch Stride

theorem walk_small : walk.SmallChecks walkKit := ⟨walk_smallTail, walk_smallLast, walk_smallAnim, walk_smallSize, walk_smallHurt⟩
theorem near_small : near.SmallChecks nearKit := ⟨near_smallTail, near_smallLast, near_smallAnim, near_smallSize, near_smallHurt⟩

/-- What a frame leaves behind in both areas it leaves behind on the way. -/
theorem Ride.leaves {P G : Ram → Prop} {l : Nat} {c : Plan.Core}
    (law : ∀ {A : Area} {s0 top : Nat} {k : A.Kit s0 top}, A.Checks k → A.SmallChecks k → k.lane = 3155 → ∀ {b : Nat} {c : Plan.Core}, Entry A.Between c → P c.p.ram →
      Truck k.watch A.listEnd b s0 l c.p.ram → (k.watch → b + 3 ≤ top) → ∀ m c', Tick A.spec c m c' → G c'.p.ram)
    (h : Ride P l c) {m : Nat} {c' : Plan.Core} (t : Tick oneOne c m c') : G c'.p.ram := by
  rcases h with ⟨g, ld, le⟩ | g
  · have x := law walk_checks walk_small rfl g.entry g.phase (b := 3066) ⟨fun _ => ld, fun _ => le, g.low, g.high⟩ (fun _ => by decide)
    rw [walk_spec] at x
    exact x m c' t
  · have x := law near_checks near_small rfl g.entry g.phase (b := 0) ⟨fun i => i.elim, fun i => i.elim, g.low, g.high⟩ (fun i => i.elim)
    rw [near_spec] at x
    exact x m c' t

/-- **A Mario who was hurt is small.** -/
theorem small_lasts : Lasting fun c => c.p.ram 0x756 = 0 where
  struck {k _ _} hk h t hA := h.leaves (G := fun r => r 0x0E = 0xA → r 0x756 = 0) (fun K S lane _ _ he h T hb _ _ t =>
    S.strikes K (N := 1262) (by rw [lane]; exact setting_out) (by omega) he h T hb (by omega) t) t hA
  next {k _ _} hk h z t e := (h.mono (Q := fun r => Hurt223 k r ∧ r 0x756 = 0) (fun h => ⟨h, z⟩) (Nat.le_refl _)).leaves (G := Slight) (fun K S lane _ _ he h T hb _ _ t => by
    obtain ⟨h, z⟩ := h
    rcases h with ⟨m, h, _, _, mu⟩ | ⟨m, h, _, mk⟩ | h
    · have : 0xC9 ≤ (_ : UInt8).toNat := h.stopped.elim (fun S => absurd (S.1.symm.trans h.engine) (by decide)) fun S =>
        S.elim (fun S => absurd (S.1.symm.trans h.engine) (by decide)) (·.2.1)
      exact S.aches K (by rw [lane]; omega) he h z T hb (by omega) t
    · exact S.aches K (by rw [lane]; omega) he h z T hb (by omega) t
    · exact Area.SmallChecks.walks K (N := 1303) (by rw [lane]; exact lagging (by decide)) (by omega) he h z T hb (by omega) t) t e

#print axioms small_lasts
end Smb.Level.Surface
