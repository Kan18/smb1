import Smb.Level.Surface.CommonStruck
import Smb.Level.Surface.SmallLasting

/-!
# Who has been hit is small, and stays so until control is back

`struck_small`: behind the tick in which he is hurt `$756` = 0. `struck_count`: and `$747` = `$FF`. `sore_small`: a tick while he is hurt keeps that, also the one in which control comes back. (In normal control: `Roams.small`; and a small Mario who is hit dies.)
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
variable {n q m : Nat} {c c' : Plan.Core}

theorem struck_small (h : Bare n q c) (play : Falling.Playing c.p.ram) (hi : placeR c.p.ram < 806400) (t : Tick oneOne c m c') (eA : c'.p.ram 0x0E = 0xA) : c'.p.ram 0x756 = 0 := by
  obtain ⟨e8, z7, z⟩ := play
  have pl := h.placed.2
  have r : Ride (Unjolted OneOn 1261) 3155 c := h.laid.ride.mono (fun g => ⟨g, e8, z7, z, fun _ _ => .inl ⟨rfl, by omega⟩⟩) (Nat.le_refl _)
  exact r.leaves (G := fun r => r 0x0E = 0xA → r 0x756 = 0) (fun K S lane _ _ he h T hb _ _ t =>
    S.strikes K (N := 1262) (by rw [lane]; exact one_on) (by decide) he h T hb (by decide) t) t eA

/-- Behind it `$747` is `$FF`. -/
theorem struck_count (h : Bare n q c) (play : Falling.Playing c.p.ram) (hi : placeR c.p.ram < 806400) (t : Tick oneOne c m c') (eA : c'.p.ram 0x0E = 0xA) : c'.p.ram 0x747 = 0xFF := by
  obtain ⟨e8, z7, z⟩ := play
  have pl := h.placed.2
  have r : Ride (Unjolted OneOn 1261) 3155 c := h.laid.ride.mono (fun g => ⟨g, e8, z7, z, fun _ _ => .inl ⟨rfl, by omega⟩⟩) (Nat.le_refl _)
  rcases ((r.next walk_checks near_checks (one_law (by decide)) (n := 1262) (by decide)).2 m c' t).2 with ⟨d, y⟩ | y | y
  · rcases y.holds with k | k | k
    · rw [eA] at k; exact absurd k.1 (by decide)
    · exact absurd k d
    · rcases k.2.2.1 with k | k
      · rw [eA] at k; exact absurd k.1 (by decide)
      · exact k.2
  · have k := y.engine; rw [eA] at k; exact absurd k (by decide)
  · have k := y.engine; rw [eA] at k; exact absurd k (by decide)

theorem sore_small (h : Bare n q c) (eA : c.p.ram 0x0E = 0xA) (lo : 0xC9 ≤ (c.p.ram 0x747).toNat) (s : Size 0xF0 c.p.ram) (hi : placeR c.p.ram < 790000) (z : c.p.ram 0x756 = 0) (t : Tick oneOne c m c')
    (e : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) : c'.p.ram 0x756 = 0 := by
  have pl := h.placed.2
  have u := (c.p.ram 0x747).toNat_lt
  have r : Ride (fun r => Hurting 1308 r ∧ r 0x756 = 0) 3155 c := h.laid.ride.mono (fun g => ⟨⟨g, eA, .inr (.inr ⟨eA, lo, by unfold Pot hurtCost; split <;> omega, s⟩)⟩, z⟩) (Nat.le_refl _)
  exact r.leaves (G := Slight) (fun K S lane _ _ he h T hb _ _ t => S.aches K (by rw [lane]; decide) he h.1 h.2 T hb (by decide) t) t e

#print axioms struck_small
#print axioms sore_small
end Smb.Level.Surface.Common
