import Smb.Level.Surface.LaidEdge
import Smb.Level.Surface.LaidReady

/-!
# `Laid` through a frame of normal control, from where he is behind his routine

`Laid.goes_awaits`: `Laid.goes_on` with the first half of `Readied` for `Upright`. So it holds too for who is in control again with a jump that waits (`Soon.Perch.ready`).
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Smb.Level.Stride (pace)
open Smb.Bound.SpeedLink (HC hc)

variable {c : Plan.Core} {r : Ram}

open Open in
/-- **`Opened.frame` anywhere on the screen.** -/
theorem Opened.frame_awaits (he : Entry last.Between c) (d : Opened c.p.ram) (g : Keel 0 c.p.ram) (u : Awaits Play.Stepped Bed.heights c.p.ram) (hale : Hale c.p.ram) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0)
    (z : c.p.ram 0x70B = 0) (hi : pace c.p.ram ≤ 811648) : ∀ m c', Tick oneOne c m c' → m = 1 ∧ Opened c'.p.ram := by
  have gap := g.gap
  have scr := screen_pace c.p.ram
  have up := awaits_promised u
  rcases d.sort (keel_few g) with ⟨s, far⟩ | ⟨s, far⟩
  · have T : Truck True openSoon.listEnd 3263 0 2879 c.p.ram :=
      ⟨fun _ => ⟨by rw [soon_end.1]; exact d.fin, far⟩, fun _ => Nat.le_of_eq gap, Nat.zero_le _, by omega⟩
    have x := soon_checks.frame (Bed.sheet_entry sheet_soon he s) hale e8 z7 z T (by decide) (by rw [soon_end.2]; decide)
      (fun x t => Map.short_of ⟨(t.load trivial).1, Nat.le_trans (t.load trivial).2 (by decide)⟩) up
    rw [soon_spec] at x
    exact fun m c' t => ⟨(x m c' t).1, .inl ((Bed.sheet_mem sheet_soon).1 (x m c' t).2.1).2⟩
  · have T : Truck True openLast.listEnd 3555 0 3171 c.p.ram := ⟨fun _ => ⟨by rw [last_end.1]; exact d.fin, by omega⟩, fun _ => Nat.le_of_eq gap, Nat.zero_le _, by omega⟩
    have at_ := places_on hale z (by rw [e8]; decide) (by omega) hi
    have x := last_checks.frame (Bed.sheet_entry sheet_last he s) hale e8 z7 z T (by decide) (by rw [last_end.2]; decide)
      (fun x t => Bed.tail_of ⟨(t.load trivial).1, Nat.le_trans (t.load trivial).2 (by decide)⟩) fun x y dl st => by
        obtain ⟨l, hl, kl⟩ := up x y dl st
        obtain ⟨v, hv, kv⟩ := at_ x y dl st
        exact ⟨l ++ v, List.mem_flatMap.2 ⟨v, hv, List.mem_map.2 ⟨l, hl, rfl⟩⟩, fun z hz => (List.mem_append.1 hz).elim (kl z) (kv z)⟩
    rw [Open.last_spec] at x
    exact fun m c' t => ⟨(x m c' t).1, .inr ((Bed.sheet_mem sheet_last).1 (x m c' t).2.1).2⟩

/-- **A frame from normal control, anywhere on the screen**, for a Mario of any size, left of pixel 3152.5. -/
theorem Laid.goes_awaits (h : Laid c) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z : c.p.ram 0x70B = 0) (u : Awaits Play.Stepped Bed.heights c.p.ram) (short : pace c.p.ram < 807040) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Mapping c'.p.ram ∧ Opened c'.p.ram ∧
      (Down c'.p.ram ∨ c'.p.ram 0x0E = 0xB ∧ c'.p.ram 0x756 = 0 ∨ Laid c' ∧ Whole c'.p.ram) := by
  have r : Ride (Unjolted OneOn 1261) 3155 c := h.ride.mono (fun g => ⟨g, e8, z7, z, fun _ _ => .inl ⟨rfl, short⟩⟩) (Nat.le_refl _)
  obtain ⟨safe, x⟩ := r.next walk_checks near_checks (one_law (by decide)) (n := 1262) (by decide)
  refine ⟨safe, fun m c' t => ?_⟩
  have T : Timely c'.p.ram := r.keel one_on (by decide) (by decide) h.timely m c' t
  have O : Opened c'.p.ram := (h.opened.frame_awaits (Entry.widen near_last_area h.ride.near.1) h.timely.keel u h.hale e8 z7 z (by omega) m c' t).2
  obtain ⟨m1, y⟩ := x m c' t
  refine ⟨m1, O.mapping T, O, ?_⟩
  rcases y with ⟨d, y⟩ | y | y
  · rcases y.holds with k | k | k
    · exact .inr (.inl k)
    · exact absurd k d
    · have := screen_pace c'.p.ram
      have := k.2.1
      exact .inr (.inr ⟨⟨(y.mono (fun _ => k.1) (Nat.le_refl _)).tighten (by omega), T, O⟩, k⟩)
  · exact .inl (.inl y.engine)
  · exact .inl (.inr y.engine)


#print axioms Laid.goes_awaits
end Smb.Level.Surface
