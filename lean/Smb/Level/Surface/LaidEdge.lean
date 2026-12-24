import Smb.Level.Surface.LaidHurt
import Smb.Level.Surface.WideTimeless

/-!
# `Laid` through a frame of normal control, anywhere on the screen

`Laid.goes` asks for `Inside`: at least 4 pixels from the screen's left edge and at most 236. Nothing in it needs that. His height behind his routine is `Upright.ahead`, and where he is then follows from
`pace` and from his being on the screen (`Hale`).

* `Opened.frame_on`: `Opened.frame` with `Upright` for `Poised` and `Inside`, and a bound of `pace`.
* `Laid.goes_on`: `Laid.goes` with the same.
* `Laid.goes_whole`: the same from `FitW` and `Wide.Whole`, as the common class has them. `Common.lean` may import this file.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Smb.Level.Stride (pace)
open Smb.Bound.SpeedLink (HC hc)

variable {c : Plan.Core} {r : Ram}

/-- What is said behind the timers of a hurt Mario is said behind the frame counter as well. -/
theorem awaits_promised {alts : List Cells} (h : Awaits Play.Stepped alts r) : Promised alts r := fun c d w st => h c d (fun a ha n _ => w a ha n) st

namespace Open
/-- **Where he is behind his routine**, from `pace` and the screen: right of pixel 2879 if the screen is at 2880 or further. -/
theorem places_on (hale : Hale r) (size : r 0x70B = 0) (does : r 0x0E ≠ 0x0B) (lo : 2880 ≤ Scroll.screen r) (hi : pace r ≤ 811648) : Promised (bandsOf places) r := by
  intro x y dl st
  have dr : Drift r x := .of_same fun a ha => dl a (by revert a; decide) (by revert a; decide)
  have sc : Scroll.screen x = Scroll.screen r := screen_congr fun a ha => dl a (by revert a; decide) (by revert a; decide)
  have up := screen_pace r
  obtain ⟨g, p, T'⟩ := moved_numbers (A := openLast) (w := False) (b := 0) (s := 2880) (l := Scroll.screen x) (dr.hale hale) ((dl _ (by decide) (by decide)).trans size)
    (by rw [dl _ (by decide) (by decide)]; exact does) ⟨False.elim, False.elim, by omega, Nat.le_refl _⟩ (by omega) st (moving_near (ex := []) (.refl _ y)) (.inl rfl)
  have s1 := T'.low
  have s2 := T'.high
  have w : Scroll.screen y < 0xFF00 := by omega
  have a := (shown_right g.firm.shown (by omega) w).1
  have q := place_of_pace g.firm.shown (T'.world (by omega)) (n := 3174) (by rw [dr.pace] at p; omega) (by decide)
  have e := place_split y
  have sub := (y 0x400).toNat_lt
  have b := (shown_right g.firm.shown (by omega) w).2
  exact in_places (y := y) (by unfold placeR; omega) (by unfold placeR; omega)
end Open

open Open in
/-- **`Opened.frame` anywhere on the screen.** -/
theorem Opened.frame_on (he : Entry last.Between c) (d : Opened c.p.ram) (g : Keel 0 c.p.ram) (u : Upright c.p.ram) (hale : Hale c.p.ram) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0)
    (z : c.p.ram 0x70B = 0) (hi : pace c.p.ram ≤ 811648) : ∀ m c', Tick oneOne c m c' → m = 1 ∧ Opened c'.p.ram := by
  have gap := g.gap
  have scr := screen_pace c.p.ram
  have up := awaits_promised (u.ahead hale (by rw [e8]; decide) z (land he.ram.mem))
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
theorem Laid.goes_on (h : Laid c) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z : c.p.ram 0x70B = 0) (u : Upright c.p.ram) (short : pace c.p.ram < 807040) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Mapping c'.p.ram ∧ Opened c'.p.ram ∧
      (Down c'.p.ram ∨ c'.p.ram 0x0E = 0xB ∧ c'.p.ram 0x756 = 0 ∨ Laid c' ∧ Whole c'.p.ram) := by
  have r : Ride (Unjolted OneOn 1261) 3155 c := h.ride.mono (fun g => ⟨g, e8, z7, z, fun _ _ => .inl ⟨rfl, short⟩⟩) (Nat.le_refl _)
  obtain ⟨safe, x⟩ := r.next walk_checks near_checks (one_law (by decide)) (n := 1262) (by decide)
  refine ⟨safe, fun m c' t => ?_⟩
  have T : Timely c'.p.ram := r.keel one_on (by decide) (by decide) h.timely m c' t
  have O : Opened c'.p.ram := (h.opened.frame_on (Entry.widen near_last_area h.ride.near.1) h.timely.keel u h.hale e8 z7 z (by omega) m c' t).2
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

/-- **The same from `FitW` and `Wide.Whole`**: his distance from the screen's left edge is -1 to 240. -/
theorem Laid.goes_whole {p : Nat} (h : Laid c) (f : Steer.FitW c.p.ram) (W : Wide.Whole p c.p.ram) (hp : p ≤ 3200) (play : Falling.Playing c.p.ram) (left : placeR c.p.ram < 807040) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Mapping c'.p.ram ∧ Opened c'.p.ram ∧
      (Down c'.p.ram ∨ c'.p.ram 0x0E = 0xB ∧ c'.p.ram 0x756 = 0 ∨ Laid c' ∧ Whole c'.p.ram) :=
  h.goes_on play.mode play.freeze play.size f.upright (W.short hp left)

#print axioms Opened.frame_on
#print axioms Laid.goes_on
#print axioms Laid.goes_whole
end Smb.Level.Surface
