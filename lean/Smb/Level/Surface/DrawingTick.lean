import Smb.Level.Surface.DrawingOne

/-!
# `Laid.stoned` and `Laid.swept` of 1-1 from `Drawing.next`

`Laid.drawing`: any drawing with 1-1's loader, over any tick from normal control or an injury; so what a drawing adds to 1-1 is its checks. `stoned_next`, `swept_next`: the statements of `Laid.stoned` and `Laid.swept` from it.
-/
namespace Smb.Level.Surface.Pictures
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Bed Void Stride

variable {r : Ram} {c c' : Plan.Core}

/-! ## A tick in 1-1 -/

/-- **Any drawing with 1-1's loader** over a tick in normal control or hurt, for a Mario of any size, however it ends. `at_`: where he is behind his routine, as long as the first area is used. -/
theorem _root_.Smb.Level.Surface.Laid.drawing {D : Drawing} {F : D.Frame void} {K : Ways soonV} (S : Drawing.Checks F K) (E : Drawing.Checks F lastK) (stop : ∀ {r}, Bed.Tail r → ¬ D.AtEnd r)
    (L : Laid c) (V : Voided c.p.ram) (Q : Map.Known F.quiet c.p.ram) (u : Readied c.p.ram) (hi : pace c.p.ram ≤ 811648) (mode : Mode c.p.ram) (at_ : K.Banded c.p.ram) :
    ∀ k c', Tick oneOne c k c' → k = 1 ∧ D.Keeps c.p.ram c'.p.ram ∧ Voided c'.p.ram := by
  have he : Entry last.Between c := L.ride.near.1.widen near_last_area
  have g := L.timely.keel
  have gap := g.gap
  have scr := L.screen
  have fin := L.opened.fin
  have hale := L.hale
  have T : Bed.Tail c.p.ram := tail_of ⟨fin, by omega⟩
  have go {k : Nat} {c' : Plan.Core} (x : k = 1 ∧ D.Keeps c.p.ram c'.p.ram ∧ void.Mem c'.p.ram) : k = 1 ∧ D.Keeps c.p.ram c'.p.ram ∧ Voided c'.p.ram := ⟨x.1, x.2.1, (void_mem.1 x.2.2).2⟩
  rw [← void_spec]
  rcases L.opened.sort (keel_few g) with ⟨s, far⟩ | ⟨s, far⟩
  · exact fun k c' t => go (Drawing.next S (entry_with he (soonV_mem he.ram.mem s V)) (stop T) Q mode u at_ k c' t)
  · have Tr : Truck Rest.lastKit.watch Rest.lullLast.listEnd 3539 2880 3155 c.p.ram := ⟨fun _ => ⟨by rw [Rest.last_end.1]; exact fin, by omega⟩, fun _ => Nat.le_of_eq gap, by omega, scr⟩
    refine fun k c' t => go (Drawing.next E (entry_with he (lastV_mem he.ram.mem s V)) (stop T) Q mode u ⟨fun e8 z => ?_, fun e z => ?_, fun e _ => ?_⟩ k c' t)
    · exact Open.places_on hale z (by rw [e8]; decide) (by omega) hi
    · exact last_bands (fine_step hale z (by rw [e]; decide) Tr g (by decide)) hi
    · exact last_bands (fine_stay hale Tr g (by decide)) hi

theorem stops (t : Bed.Tail r) : ¬ Map.Known (Map.own Tend.lastCall) r := fun o => Nat.lt_irrefl _ (Stone.before_end (Nat.le_refl _) o t)

/-- **`Laid.stoned`**, word for word, from `Drawing.next`. -/
theorem stoned_next (L : Laid c) (V : Voided c.p.ram) (S : Stone.Stoned c.p.ram) (u : Readied c.p.ram) (hi : pace c.p.ram ≤ 811648)
    (mode : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0 ∨ Aching c.p.ram) : ∀ k c', Tick oneOne c k c' → k = 1 ∧ Stone.Stoned c'.p.ram ∧ Stone.Past c.p.ram c'.p.ram := fun k c' t =>
  have x := L.drawing stone_soon stone_last stops V (fun _ h => nomatch h) u hi mode (.free (List.mem_singleton.2 rfl)) k c' t
  ⟨x.1, x.2.1.1 S, x.2.1.2⟩

/-- He is right of the blocks behind his routine, with the screen's edge at pixel 2845 or further. -/
theorem right_banded (L : Laid c) (lo : 2845 ≤ Scroll.screen c.p.ram) (hi : pace c.p.ram ≤ 811648) : Sweep.soonP.Banded c.p.ram := by
  have scr := L.screen
  have hale := L.hale
  have ready {x : Ram} (rd : Play.Ready c.p.ram x) : Hale x ∧ Scroll.screen x = Scroll.screen c.p.ram ∧ pace x = pace c.p.ram := ⟨rd.drift.hale hale, screen_congr rd.load, rd.drift.pace⟩
  refine ⟨fun e8 z x y dl st => ?_, fun e z x y rd st => ?_, fun e _ x y rd st => ?_⟩
  · have dr : Drift c.p.ram x := .of_same fun a ha => dl a (by revert a; decide) (by revert a; decide)
    have sc : Scroll.screen x = Scroll.screen c.p.ram := screen_congr fun a ha => dl a (by revert a; decide) (by revert a; decide)
    exact Sweep.right_step (dr.hale hale) ((dl _ (by decide) (by decide)).trans z) (by rw [dl _ (by decide) (by decide), e8]; decide) (by omega) (by omega) (by rw [dr.pace]; exact hi) st
  · obtain ⟨h, sc, p⟩ := ready rd
    exact Sweep.right_step h ((rd.keep _ (by decide)).trans z) (by rw [rd.keep _ (by decide), e]; decide) (by omega) (by omega) (by omega) st
  · obtain ⟨h, sc, p⟩ := ready rd
    exact Sweep.right_size h (by omega) (by omega) (by omega) st

/-- **`Laid.swept`**, word for word, from `Drawing.next`. -/
theorem swept_next (L : Laid c) (V : Voided c.p.ram) (N : Bounce.NoTile c.p.ram) (lo : 2845 ≤ Scroll.screen c.p.ram) (u : Readied c.p.ram) (hi : pace c.p.ram ≤ 811648)
    (mode : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0 ∨ Aching c.p.ram) : ∀ k c', Tick oneOne c k c' → k = 1 ∧ Sweep.Keeps c.p.ram c'.p.ram := fun k c' t =>
  have x := L.drawing sweep_soon sweep_last stops V (Sweep.quiet_of V N) u hi mode (right_banded L lo hi) k c' t
  ⟨x.1, x.2.1.1⟩

#print axioms stoned_next
#print axioms swept_next
end Smb.Level.Surface.Pictures
