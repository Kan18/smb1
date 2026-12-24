import Smb.Level.Surface.SweepSet

/-!
# In front of a grab the rows above the way by the pole are empty

`sky_of`: `Home.clearSky` from `Opened`, `Voided` and `Sweep.Swept`, with the screen's left edge at `skyFrom` or further. `Path.sky_at`: `Remains.sky`, from `Sweep.Swepts`, which is carried (`Sweep.swept_carried`).
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room Bed
open Smb.Bound.SpeedLink (HC hc)

variable {n q : Nat} {c c' : Plan.Core} {r : Ram}

/-- Pixel of the screen's left edge: the columns up to 204 are drawn. -/
def skyFrom : Nat := 2912
theorem sky_told : ([Open.soonSheet, Open.lastSheet].all fun S => S.calls.all fun i => decide (endOf i ≤ 204) || Home.clearSky.all (Map.tells (S.stateOf i ++ S.extra ++ Void.sheet.extra ++ Sweep.skies 156))) = true := by native_decide
theorem skies_done : ((List.range 157).all fun i => decide (endOf i ≤ 204) || (Sweep.skies 156).all (Map.tells (Sweep.skies i))) = true := by native_decide

theorem sky_of (h : Opened r) (V : Void.Voided r) (W : Sweep.Swept r) (g : Keel 0 r) (lo : skyFrom ≤ Scroll.screen r) : Map.Known Home.clearSky r := by
  have z : skyFrom = 2912 := rfl
  have b := g.gap
  have f := keel_few g
  have four : Map.Known (Sweep.skies 156) r := by
    obtain ⟨i, le, o, e⟩ := place_of V g
    have t := List.all_eq_true.1 skies_done i (List.mem_range.2 (Nat.lt_succ_of_le le))
    rw [Bool.or_eq_true, decide_eq_true_eq] at t
    exact fun d hd => Map.tells_mem (List.all_eq_true.1 (t.resolve_left (by omega)) d hd) (W i le o)
  have go {S : Sheet} (m : S ∈ [Open.soonSheet, Open.lastSheet]) (p : (S.calls.all (placed S)) = true) (h : S.Holds r) : Map.Known Home.clearSky r := by
    obtain ⟨e, i, hi, k⟩ := h
    have a := (placed_end (List.all_eq_true.1 p i hi) k).1
    have t := List.all_eq_true.1 (List.all_eq_true.1 sky_told S m) i hi
    rw [Bool.or_eq_true, decide_eq_true_eq] at t
    have t := t.resolve_left (by omega)
    exact fun d hd => Map.tells_mem (List.all_eq_true.1 t d hd) fun x hx =>
      (List.mem_append.1 hx).elim (fun hx => (List.mem_append.1 hx).elim (fun hx => (List.mem_append.1 hx).elim (k x) (e x)) (V.map.1 x)) (four x)
  exact h.elim (go (by simp) Open.soon_placed) (go (by simp) Open.last_placed)

/-- **The rows above the way are empty in front of a grab.** -/
theorem Path.sky_at (h : Path n q c) (hq : q < 1416) (V : Void.Voided c.p.ram) (W : Sweep.Swepts q c) (t : Tick oneOne c 1 c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) : Map.Known Home.clearSky c.p.ram := by
  have far := h.reach (by have := h.few hq; omega) V t on
  have edge := h.reach_edge far
  have p := h.busied.placed.1
  have e := screen_left c.p.ram
  refine sky_of h.laid.opened V ((W.resolve_left fun k => ?_).resolve_left (by omega)) h.laid.timely.keel (by show 2912 ≤ _; omega)
  unfold Blocks.Far at k; omega

#print axioms sky_of
#print axioms Path.sky_at
end Smb.Level.Surface.Common
