import Smb.Level.Surface.LaidEdge
import Smb.Level.Surface.LaidPole
import Smb.Level.Surface.OpenHills

/-!
# The facts of the sheets that are asked for by name

* `opened_next : OpenedNext`: a tick from normal control, anywhere on the screen up to pixel 3170.5, keeps `Opened` and the loader in time.
* `opened_dry : OpenedDry`: no tile that the loader has drawn is a coin's.
* `pole_told : PoleTold`: behind the pole the sheet has a tile of the pole in each of the rows 0 to 9 of its column.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Smb.Level.Stride (pace)

variable {c : Plan.Core}

open Open in
/-- **`Opened.next` anywhere on the screen**, for a Mario of any size, however the tick ends. As `Opened.frame_on`, and with the loader. -/
theorem Opened.next_on (he : Entry last.Between c) (d : Opened c.p.ram) (g : Keel 0 c.p.ram) (u : Upright c.p.ram) (hale : Hale c.p.ram) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0)
    (z : c.p.ram 0x70B = 0) (hi : pace c.p.ram ≤ 811648) : ∀ m c', Tick oneOne c m c' → m = 1 ∧ Opened c'.p.ram ∧ Keel 0 c'.p.ram := by
  have gap := g.gap
  have scr := screen_pace c.p.ram
  have up := awaits_promised (u.ahead hale (by rw [e8]; decide) z (land he.ram.mem))
  rcases d.sort (keel_few g) with ⟨s, far⟩ | ⟨s, far⟩
  · have T : Truck True openSoon.listEnd 3263 0 2879 c.p.ram :=
      ⟨fun _ => ⟨by rw [soon_end.1]; exact d.fin, far⟩, fun _ => Nat.le_of_eq gap, Nat.zero_le _, by omega⟩
    have x := soon_checks.frame (Bed.sheet_entry sheet_soon he s) hale e8 z7 z T (by decide) (by rw [soon_end.2]; decide)
      (fun x t => Map.short_of ⟨(t.load trivial).1, Nat.le_trans (t.load trivial).2 (by decide)⟩) up
    rw [soon_spec] at x
    intro m c' t
    obtain ⟨m1, a, _, k⟩ := x m c' t
    have s := ((Bed.sheet_mem sheet_soon).1 a).2
    exact ⟨m1, .inl s, k soon_end.1 (over_of soon_placed (by decide) s) g⟩
  · have T : Truck True openLast.listEnd 3555 0 3171 c.p.ram := ⟨fun _ => ⟨by rw [last_end.1]; exact d.fin, by omega⟩, fun _ => Nat.le_of_eq gap, Nat.zero_le _, by omega⟩
    have at_ := places_on hale z (by rw [e8]; decide) (by omega) hi
    have x := last_checks.frame (Bed.sheet_entry sheet_last he s) hale e8 z7 z T (by decide) (by rw [last_end.2]; decide)
      (fun x t => Bed.tail_of ⟨(t.load trivial).1, Nat.le_trans (t.load trivial).2 (by decide)⟩) fun x y dl st => by
        obtain ⟨l, hl, kl⟩ := up x y dl st
        obtain ⟨v, hv, kv⟩ := at_ x y dl st
        exact ⟨l ++ v, List.mem_flatMap.2 ⟨v, hv, List.mem_map.2 ⟨l, hl, rfl⟩⟩, fun z hz => (List.mem_append.1 hz).elim (kl z) (kv z)⟩
    rw [Open.last_spec] at x
    intro m c' t
    obtain ⟨m1, a, _, k⟩ := x m c' t
    have s := ((Bed.sheet_mem sheet_last).1 a).2
    exact ⟨m1, .inr s, k last_end.1 (over_of last_placed (by decide) s) g⟩

theorem opened_next : OpenedNext := fun he d g h hi => d.next_on he g h.upright h.hale h.does h.free h.size hi
theorem opened_dry : OpenedDry := fun h => h.dry
theorem pole_told : PoleTold := by unfold PoleTold; native_decide

#print axioms opened_next
#print axioms opened_dry
#print axioms pole_told
end Smb.Level.Surface
