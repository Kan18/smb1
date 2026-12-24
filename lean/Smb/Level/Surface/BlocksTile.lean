import Smb.Level.Play.TileFar
import Smb.Level.Surface.BlocksRace

/-!
# No tile is missing where the screen has gone on, for who is in time

The loader draws columns 176 to 179 over the cells `$578` to `$57B` of the map's buffer when the screen's edge comes to pixel 2848, so nothing struck may still have to be put back there.

`Tiled q c`: he is too late for the pole (`Far`), or the edge is left of pixel 2845, or no tile is missing (`NoTile`). It holds in front of every tick; he may walk back, the screen does not. `tiled_carried`: it is carried beside
`Hushed`. The tiles alone are counted (`Tiles`): behind a strike they are back 63 frames later at most, at pixel 2908.5; and the edge leaves pixel 2844 only when he is at pixel 2916 or further (`edge_goes`).
-/
namespace Smb.Level.Surface.Blocks
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.SpeedLink (HC hc)
open Bounce (NoTile Tiling Advance)
open Common (Path Sick Leapt Raised Carried)

variable {n q B : Nat} {c c' : Plan.Core} {r r' : Ram}

/-! ## The level's numbers -/

/-- Pixel 2908.5, in 1/256 pixel: behind it no tile is missing. -/
def tileRim : Nat := 744576
theorem tile_fits : race.toRange.TileFits tileRim := by unfold Bounce.Range.TileFits; decide

/-- **Too late for the pole.** -/
def Far (q : Nat) (c : Plan.Core) : Prop := pace c.p.ram + 640 * (1416 - q) < 807808
/-- **What is carried for `Remains.sky`.** -/
def Tiled : Smb.Level.Cls := fun q c => Far q c ∨ (2845 ≤ (hc c.p.ram).L.toNat → NoTile c.p.ram)
/-- The count of the tiles, as long as the scores are bounded; from then on none is missing, or he is too late. -/
def Tiles : Smb.Level.Cls := fun q c => (q ≤ 1328 → ∃ s, Tiling race.toRange tileRim pace s c.p.ram ∧ Dues s c.p.ram) ∧ (1328 ≤ q → NoTile c.p.ram ∨ Far q c)

/-! ## The screen's edge -/

/-- What a tick does to the edge: it does not go back, and it goes beyond pixel 2844 only with him behind pixel 2916. -/
structure Edges (r r' : Ram) : Prop where
  on : (hc r).L.toNat ≤ (hc r').L.toNat
  far : (hc r).L.toNat ≤ 2844 → 2845 ≤ (hc r').L.toNat → 746496 < pace r'

/-- `pace` is his place, or more. -/
theorem whole_place {p : Nat} (hp : p ≤ 65000) (W : Wide.Whole p r) : placeR r ≤ pace r := by
  have lo := W.low; have hi := W.high
  exact (Wide.pace_place W.hale.firm.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)).1

theorem edge_drift (d : Drift r r') : Edges r r' := by
  have e := (Wide.dist_drift d).2.1
  exact ⟨by rw [e]; exact Nat.le_refl _, fun a b => by rw [e] at b; omega⟩

theorem whole_less (W : Wide.Whole 3162 r) (l : (hc r).L.toNat ≤ 2844) : Wide.Whole 2920 r := ⟨W.hale, W.low, by omega, W.seen⟩

theorem edge_sights (h : Common.Calm n q c) (s : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram) : Edges c.p.ram c'.p.ram := by
  have near := (Common.sight_near h.bare h.play s).1
  rcases s with s | s
  · exact edge_drift s.still.drift
  · have W := h.bare.wide
    have play := h.play
    have hi := W.high
    have pl := (Wide.place_px c.p.ram)
    have d := (W.dist (by decide)).2.1
    have big : Wide.Whole 65000 c.p.ram := ⟨W.hale, W.low, by omega, W.seen⟩
    have x := Wide.whole_step (Nat.le_refl _) big s play.size play.mode (by omega)
    have up := whole_place (Nat.le_refl _) x.1
    refine ⟨x.2.2.2.1, fun a b => ?_⟩
    by_cases f : placeR c'.p.ram < 2920 * 256
    · have := (Wide.whole_step (by decide) (whole_less W a) s play.size play.mode f).1.high
      omega
    · omega

theorem edge_sick (V : Void.Bare c.p.ram) (hB : B < 801280) (hq : q < 1415) (h : Sick Raised B n q c) (t : Tick oneOne c 1 c') (e : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) :
    Edges c.p.ram c'.p.ram := by
  have dies (d : Common.Dying c') : False := by have d := d.does; rcases e with e | e <;> rw [e] at d <;> exact absurd d (by decide)
  rcases h with h | h | h
  · cases ((h.tick Common.raised_heights (by omega)).2 1 c' t).2 with
    | on _ _ T => exact edge_drift T.drift
    | runs _ _ _ T => exact edge_drift T.drift
    | dying d => exact (dies d).elim
  · have go (K : Wake.Kept 3162 c.p.ram c'.p.ram) (eA : c'.p.ram 0x0E = 0xA) : Edges c.p.ram c'.p.ram := by
      have up := whole_place (by decide) K.whole
      refine ⟨K.edge.1, fun a b => ?_⟩
      by_cases f : placeR c'.p.ram + 1024 ≤ 2920 * 256
      · have := (((Wake.hurt_whole (p := 2920) (by decide) h.entry h.untouched (h.hundred (by omega)) (whole_less h.wide a) h.task h.count h.small).2 1 c' t).2 eA (.inl f)).whole.high
        omega
      · omega
    cases ((h.tick Common.raised_heights (by omega) (by show _ < 806912 + 640; omega) V).2 1 c' t).2 with
    | on h' K => exact go K h'.task
    | last h' K => exact go K h'.task
    | dying d => exact (dies d).elim
  · have z : c.p.ram 0x70B = 0 := h.size.resolve_right fun k => by
      have x := Shrink.Counting.done (r := c.p.ram) (.inr (.inr ⟨h.task, by rw [h.count]; decide, h.size⟩)) (.inr (.inr ⟨h.task, by rw [h.count]; decide⟩))
      rw [x] at k; exact absurd k.1 (by decide)
    have K := ((Wake.hurt_ends (p := 3162) (by decide) h.entry h.wide h.task h.count z h.untouched.task).2 1 c' t).2.2
    refine ⟨K.edge.1, fun a b => ?_⟩
    have := ((Wake.hurt_ends (p := 2920) (by decide) h.entry (whole_less h.wide a) h.task h.count z h.untouched.task).2 1 c' t).2.2.whole.high
    omega

/-! ## The class -/

theorem Far.next (h : Far q c) (hq : q < 1415) (g : pace c'.p.ram ≤ pace c.p.ram + 640) : Far (q + 1) c' := by unfold Far at *; omega

/-- **Both are carried**, beside any `R` as in `hushed_carried`. -/
theorem tiled_carried {R : Smb.Level.Cls} (hB : B < 801280) (rows : Carried B R) (says : ∀ {q c}, R q c → q ≤ race.until_ → Lanes.Rowed c.p.ram) :
    Carried B fun q c => (R q c ∧ Hushed q c.p.ram) ∧ Tiles q c ∧ Tiled q c where
  start {q c} a d h := by
    refine ⟨⟨rows.start a d h, h.hushed a d⟩, ⟨fun _ => ⟨7, .start h.at_rest (by decide), Score.most, h.count, by have := coat_le c.p.ram; unfold Score.most; omega⟩, fun _ => .inl h.at_rest.no_tile⟩, .inr fun _ => h.at_rest.no_tile⟩
  next {n q c c'} hq b s x K H t o := by
    obtain ⟨⟨r, s⟩, T, V⟩ := s
    have row := rows.next hq b r x K H t o
    obtain ⟨s', each, any⟩ := s.steps hB hq b x K H t o (says row)
    have g := (pays hB hq b s.slim x K H t o).gains
    have y : Common.Busied n q c := x.elim Path.busied (·.elim (Sick.busied hB) Leapt.busied)
    have E : Edges c.p.ram c'.p.ram := by
      rcases x with h | h | h
      · refine edge_sights (.inl h) ?_
        rcases o with e | e
        · exact h.sights t e
        · obtain ⟨_, k⟩ := H h.play.mode e; exact h.sights_hit t k.sore.1.lock
      · exact edge_sick b.1.bare hB hq h t o
      · exact edge_sights (.inr h) (h.sights t)
    -- where he strikes nothing any more, none goes missing
    have keep (k : NoTile c.p.ram) (far : Unstruck.from_ < pace c.p.ram) : NoTile c'.p.ram := let ⟨_, _, A⟩ := any; k.next A far
    have T' : Tiles (q + 1) c' := by
      by_cases e : q < 1328
      · obtain ⟨m, k, d⟩ := T.1 (Nat.le_of_lt e)
        obtain ⟨m', A, d'⟩ := each e m d
        have k' := k.next tile_fits A
        refine ⟨fun _ => ⟨m', k', d'⟩, fun u => ?_⟩
        rcases k'.2 with z | ⟨a, D, w⟩
        · exact .inl z
        · refine .inr ?_
          have w : pace c'.p.ram + 640 * (a + 5 * m') ≤ 744576 := w
          unfold Far; omega
      · refine ⟨fun u => by omega, fun _ => ?_⟩
        rcases T.2 (by omega) with k | k
        · by_cases f : Unstruck.from_ < pace c.p.ram
          · exact .inl (keep k f)
          · refine .inr (Far.next ?_ hq g)
            unfold Unstruck.from_ at f
            unfold Far; omega
        · exact .inr (k.next hq g)
    refine ⟨⟨row, s'⟩, T', ?_⟩
    rcases V with V | V
    · exact .inl (V.next hq g)
    · by_cases l : 2845 ≤ (hc c.p.ram).L.toNat
      · refine .inr fun _ => keep (V l) ?_
        have pl := Wide.place_px c.p.ram
        have d := (y.wide.dist (by decide)).1
        have := y.placed.1
        unfold Unstruck.from_; omega
      · by_cases l' : 2845 ≤ (hc c'.p.ram).L.toNat
        · have f := E.far (by omega) l'
          by_cases u : q + 1 ≤ 1328
          · obtain ⟨m, k, _⟩ := T'.1 u
            exact .inr fun _ => k.done (show 744576 < pace c'.p.ram by omega)
          · exact (T'.2 (by omega)).elim (fun k => .inr fun _ => k) .inl
        · exact .inr fun k => absurd k l'

#print axioms tiled_carried
end Smb.Level.Surface.Blocks
