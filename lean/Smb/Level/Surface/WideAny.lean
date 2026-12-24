import Smb.Level.Surface.SightWalkHead
import Smb.Level.Surface.SightWalkTail
import Smb.Level.Surface.SightNearHead
import Smb.Level.Surface.SightNearTail
import Smb.Level.Surface.WideSight
import Smb.Level.Surface.WideInside

/-! # `SightMove` for both stages of the surface, at any size -/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface
open Smb.Bound.Opening33 (X)

theorem walk_sight_checks : Area.SightChecks walkKit :=
  ⟨walk_sightCool, walk_sightHole, walk_sightRel, walk_sightDraw, walk_sightKeeps, walk_sightStart, walk_sightGate, walk_sightHead, walk_sightTail⟩
theorem near_sight_checks : Area.SightChecks nearKit :=
  ⟨near_sightCool, near_sightHole, near_sightRel, near_sightDraw, near_sightKeeps, near_sightStart, near_sightGate, near_sightHead, near_sightTail⟩

/-- `Stage.see_move` with nothing asked of `$756` and `$79E`. -/
theorem Stage.sight_move {F : Nat → X → Nat → Prop} {N n m : Nat} {c c' : Plan.Core} (R : Runner 3155 N F) (hn : n < N) (hN : N ≤ 1302) (h : Stage F n c)
    (u : Unjolted F n c.p.ram) (t : Tick oneOne c m c') : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := by
  rcases h with ⟨g, ld, le⟩ | g
  · have x := walk_sight_checks.frame walk_checks R hn (c' := c') (m := m) g.entry u (b := 3066) (l := 40 + 3 * n) ⟨fun _ => ld, fun _ => le, g.low, g.high⟩ (fun _ => by decide) (by omega)
    rw [walk_spec] at x
    exact x t
  · have x := near_sight_checks.frame near_checks R hn (c' := c') (m := m) g.entry u (b := 0) (l := 40 + 3 * n) ⟨fun i => i.elim, fun i => i.elim, g.low, g.high⟩ (fun i => i.elim) (by omega)
    rw [near_spec] at x
    exact x t

#print axioms Stage.sight_move
end Smb.Level.Surface.Wide
