import Smb.Level.Surface.WideFooting
import Smb.Level.Surface.EdgeFar

/-!
# The floor under him is drawn in time

`Mapping.soled_near`: `Mapping.soled_on` for whoever is at most 243 pixels right of the screen's left edge, with nothing asked of the screen. Short of pixel 2704 for the screen only column 191 is not
drawn, and he is left of pixel 2949 then.
`edge_seen`: `edge_near` with it, without its premise `drawn`.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface.Falling Stride
open Smb.Bound.SpeedLink (HC hc)

variable {r q : Ram}

theorem floor_late : ((List.range 7).all fun m => let l : Bed.Late := ⟨0x688 + m, 0, 0x54, []⟩
    Bed.tellsLate Bed.soonSheet l (184 + m) && Bed.tellsLate Bed.lastSheet l (184 + m)) = true := by native_decide
theorem soles_split : (soles31.all fun a => soles24.contains a || (List.range 7).any fun m => (0x688 + m).toUInt16 == a) = true := by native_decide

/-- **All of the floor but column 191**, with the screen at pixel 2688 or more. -/
theorem Mapping.floor31 (h : Mapping r) (s : 2688 ≤ Scroll.screen r) : ∀ a ∈ soles31, r a = 0x54 := by
  intro a ha
  have t := List.all_eq_true.1 soles_split a ha
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, List.mem_range, beq_iff_eq] at t
  rcases t with t | ⟨m, hm, rfl⟩
  · exact h.floors a t
  · have t := List.all_eq_true.1 floor_late m (List.mem_range.2 hm)
    simp only [Bool.and_eq_true] at t
    exact h.celled.elim (fun x => Bed.late_cell t.1 Bed.soon_placed x h.charts.timely.keel (by omega)) fun x => Bed.late_cell t.2 Bed.last_placed x h.charts.timely.keel (by omega)

/-- **Floor under him and no coin at his head**, on the whole way. -/
theorem Mapping.soled_near (h : Mapping r) (e : ∀ a ∈ Steer.lows, q a = r a) (lo : 655360 ≤ placeR q) (hi : placeR q < 851968)
    (near : placeR q < 256 * (Scroll.screen r : Int) + 62336) : Soled q ∧ Falling.Bare q := by
  by_cases d : 750592 ≤ placeR q → placeR q < 786432 → 2704 ≤ Scroll.screen r
  · exact h.soled_on e lo hi d
  · simp only [Classical.not_imp, Nat.not_le] at d
    obtain ⟨d1, d2, d3⟩ := d
    -- the coins and the 24 cells are as elsewhere
    have ps : Falling.Bare q := fun a ha => by
      rw [e a (List.mem_append_left _ ha)]
      refine h.coins a ?_
      simp only [restRows, headRows, brows, List.mem_append] at ha ⊢
      exact .inl (ha.elim (fun h => .inl (.inr h)) .inr)
    refine ⟨⟨fun a ha => (e a (List.mem_append_right _ (List.mem_filter.1 ha).1)).trans (h.floors a ha), .inr (.inr (.inr ⟨fun a ha => ?_, UInt8.lt_iff_toNat_lt.2 ?_⟩))⟩, ps⟩
    · exact (e a (List.mem_append_right _ (List.mem_filter.1 ha).1)).trans (h.floor31 (by omega) a ha)
    · have h1 := (q 0x6D).toNat_lt; have h2 := (q 0x86).toNat_lt; have h3 := (q 0x400).toNat_lt
      unfold placeR at d1 near
      show _ < 192; omega

#print axioms Mapping.soled_near
end Smb.Level.Surface

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Falling (restRows headRows brows soles)

variable {c c' : Plan.Core} {n : Nat}

open Stride in
/-- **`edge_near` without `drawn`**: one tick for anyone on the screen, left of pixel 3009.5. -/
theorem edge_seen (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitW c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (M : Mapping c.p.ram) (hi : placeR c.p.ram < 770432) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ (NextF n c c' ∨ Rims n c c') := by
  have scr := M.screen
  have w := UInt16.lt_iff_toNat_lt.1 f.world
  rw [← screen_left] at w
  have near := (shown_right f.shown (by omega) w).2
  rw [place_split] at near
  have sub := (c.p.ram 0x400).toNat_lt
  refine edge_tick hn E S f H v hi fun q e a b l => ⟨M.overhead_on e f.shown (by omega) w (by omega) (by omega),
    (M.soled_near (fun a ha => e a ?_) (by rw [← screen_left] at l; omega) (by omega) (by unfold placeR at b ⊢; omega)).1⟩
  simp only [lows, restRows, headRows, brows, soles, List.mem_append] at ha ⊢
  exact ha.elim (fun h => .inl (h.elim (fun h => .inl (.inr h)) .inr)) .inr

#print axioms edge_seen
end Smb.Level.Surface.Steer
