import Smb.Level.Surface.CommonBase
import Smb.Level.Surface.LagPole
import Smb.Level.Surface.CommonHit
import Smb.Level.Surface.TreadPlace
import Smb.Level.Surface.LaneTick
import Smb.Level.Surface.BlocksTile
import Smb.Level.Surface.SkyAt

/-!
# From the exit pipe to the pole: 1943

`Missing` (`CommonClass.lean`) is proved: every class in it is carried from the exit pipe to the pole, up to charge 1415.

* `Base`: the map (`Voided`), the sixth slot (`NoUp`), the pole's cells (`Tended`) and the stairs' (`Stoned`).
* `Clocked2`: how late he is, so that a grab with the screen far behind him comes late enough.
* `Own`: the goombas in their row (`Laned`), the struck blocks and their tiles (`Hushed`, `Tiles`, `Tiled`), the four cells by the pole that those share (`Swepts`), and his collision box while he is hurt (`Fits`).
* `Meek`, `Nimble`: he is small once he has been hit, and his speed and height in front of a hit.

`bound_1943`: no clean input shorter than 1943 frames leaves World 1-1.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)

variable {n q : Nat} {c c' : Plan.Core}

/-! ## All that is carried -/

/-- Whoever is hurt stays left of this place (pixel 3125): between `hitReach` and pixel 3130. -/
abbrev hurtStop : Nat := 800000

/-- The goombas, the struck blocks, the four cells by the pole, and his collision box while he is hurt. -/
def Own : Smb.Level.Cls := fun q c => (((Lanes.Laned q c ∧ Blocks.Hushed q c.p.ram) ∧ Blocks.Tiles q c ∧ Blocks.Tiled q c) ∧ Sweep.Swepts q c) ∧ Fits q c
/-- **All of it.** -/
def All : Smb.Level.Cls := fun q c => Base q c ∧ Clocked2 q c ∧ Meek q c ∧ Own q c ∧ Nimble q c

theorem own_low {n q : Nat} {c c' : Plan.Core} (hq : q < 1416) (_ : Base q c) (s : Own q c) (h : Path n q c) (t : Tick oneOne c 1 c') (e : c'.p.ram 0x0E = 8) (f : Steer.Fresh c'.p.ram) (v : c'.p.ram 0x9F = 0xFC) : 0x6800 ≤ Arcs.drop c'.p.ram :=
  Int.le_trans (by decide) (Lanes.Laned.tall (by omega) s.1.1.1.1 h.busied t e f v)
theorem own_last : LastFrame hurtStop fun q c => Base q c ∧ Own q c where
  low hq s h t e v d :=
    have w := Lanes.Laned.low (by decide) (by omega) s.2.1.1.1.1 h t e v d
    ⟨w.1, w.2, h.tread_place hq s.2.2 t e v d⟩
theorem own_carried : Carried hurtStop Own :=
  (Sweep.swept_carried (by decide) (Blocks.tiled_carried (by decide) (Lanes.laned_kept.carried (by decide)) fun s l => (s.2 (Nat.le_trans l (by decide))).rowed) fun s => ⟨s.1.2, s.2.2⟩).and (fits_carried (by decide))

/-- He dies, or is hurt. -/
theorem Busied.dies (h : Busied n q c) (hq : q < 1910) (e : c'.p.ram 0x0E = 0xB) (t : Tick oneOne c 1 c') : Dying c' := by
  have m : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 0xA := h.mode.imp (·.1) (·.1)
  have M : OnMap c' := OnMap.next ⟨h.entry, h.untouched⟩ (by unfold Leaves; rcases m with m | m <;> rw [m] <;> decide) t
  exact ⟨e, M.entry, M.untouched⟩

theorem all_healed : Healed hurtStop All where
  low hq s := own_last.low hq ⟨s.1, s.2.2.2.1⟩
  bare s := s.1.1.bare
  none s := s.1.2.1
  struck hq s h t o := (h.busied.no_up (by omega) s.1.2.1 t).2 o |>.elim (fun e => .inr (struck_of (fun s : All _ _ => s.2.2.1) hq s h t e)) fun e => .inl (h.busied.dies (by omega) e t)

/-- **All of it is carried.** -/
theorem all_carried : Carried hurtStop fun q c => Clocked2 q c ∧ Meek q c ∧ Own q c ∧ Nimble q c :=
  (clocked_carried (by decide)).and (meek_carried.and (own_carried.nimble (by decide) (fun hq b s h t e f v => own_low (by omega) b s h t e f v) own_last))
theorem all_hit : ∀ {n q c c'}, q < 1415 → All q c → Path n q c → Tick oneOne c 1 c' → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised hurtStop n' (q + 1) c' :=
  hit_of (by decide) fun s => ⟨s.1, s.2.2.2.2⟩

/-- **`Missing`.** -/
theorem missing : Missing All (Sick Raised hurtStop) Leapt where
  given q hq := {
    charts := fun s h => h.charted s.1
    tall := fun s h t e f v => Int.le_trans (by decide) (own_low hq s.1 s.2.2.2.1 h t e f v)
    opened := opened_next
    dry := opened_dry }
  set a d r := ⟨kept_base.start a d r, all_carried.start a d r⟩
  stays {n q c c'} hq s h t o := by
    have b := h.elim Path.busied (·.elim (Sick.busied (by decide)) Leapt.busied)
    have hit (e8 : c.p.ram 0x0E = 8) (eA : c'.p.ram 0x0E = 0xA) : ∃ n', Sick Raised hurtStop n' (q + 1) c' := by
      rcases h with h | h | h
      · exact all_hit hq s h t eA
      · rcases h with h | h | h <;> exact absurd (e8.symm.trans h.task) (by decide)
      · exact struck_of (fun s : All _ _ => s.2.2.1) hq s h t eA
    exact ⟨kept_base.next hq s.1 b t o, all_carried.next hq s.1 s.2 h (·.charted s.1) hit t o⟩
  sick := Sick.does
  hit hq s h t o := (h.busied.no_up (by omega) s.1.2.1 t).2 o |>.elim (fun e => .inr (all_hit hq s h t e)) fun e => .inl (h.busied.dies (by omega) e t)
  heals := all_healed.heals (by decide)
  waits := Leapt.waits
  misses := Leapt.no_grab
  springs := all_healed.springs
  stage hq s h t on := by
    have few := h.few hq
    exact stage_at hq s.1.2.2.1 s.1.1 h t on (s.2.2.2.1.1.1.1.2.idle hq h (h.reach (by omega) s.1.1 t on)) (h.sky_at hq s.1.1 s.2.2.2.1.1.2 t on)
  stairs hq s h t on _ := h.at_stairs hq s.1.1 s.1.2.2.2 t on
  late hq s h t on _ e := clocked_late hq s.1 s.2.1 h t on e
  small hq s h t on := clocked_small hq s.1 s.2.1 h t on

/-- **No clean input shorter than 1943 frames leaves World 1-1.** -/
theorem bound_1943 : Smb.Plan.CpuCleanBound 1943 := bound_of_missing missing

#print axioms bound_1943
end Smb.Level.Surface.Common
