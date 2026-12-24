import Smb.Level.Surface.PrimeTick
import Smb.Level.Surface.PrimeLaid
import Smb.Level.Surface.PerchEnds
import Smb.Level.Surface.CommonSick

/-!
# From a jump that waits back to `Path`

`Leapt.next`: control is back and a jump from the floor waits (`Leapt`, `CommonSick.lean`). A tick from there, left of pixel 3040, ends as one from `Path` does (`Goal`), or it is paused and he is as he was. `Leapt.no_grab`: it does not end at
the pole.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Level.Surface.Soon
open Smb.Bound.Opening33 (readX)

variable {n q m : Nat} {c c' : Plan.Core}

theorem Bare.whole8 (h : Bare n q c) (play : Falling.Playing c.p.ram) (hi : placeR c.p.ram < 807040) (t : Tick oneOne c m c') (left : placeR c'.p.ram < 3162 * 256) : Wide.Whole 3162 c'.p.ram := by
  obtain ⟨e8, z7, z⟩ := play
  rcases h.laid.ride with ⟨g, a, b⟩ | g
  · exact Wide.walk_whole (by decide) g.entry h.wide e8 z7 z hi a b t left
  · exact Wide.near_whole (by decide) g.entry h.wide e8 z7 z hi g.low t left

/-- `Path.sights`. -/
theorem Bare.sights (h : Bare n q c) (play : Falling.Playing c.p.ram) (hi : placeR c.p.ram < 807040) (t : Tick oneOne c m c') (e8 : c'.p.ram 0x0E = 8) : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := by
  obtain ⟨e8r, z7, z⟩ := play
  have W := h.wide
  have hs := W.high
  have e := screen_left c.p.ram
  rcases h.laid.ride with ⟨g, a, b⟩ | g
  · exact Wide.walk_sight g.entry W.hale e8r z7 z (W.short (by decide) hi) a b (by omega) t
  · exact Wide.near_sight g.entry W.hale e8r z7 z (W.short (by decide) hi) g.low (by omega) t

/-- **One tick with a jump that waits.** `n`, `q` count on as in `Path.far`. -/
theorem Leapt.next (h : Leapt n q c) (hn : n ≤ 401) : Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ (Goal n q c c' ∨ Leapt n (q + 1) c') := by
  have ⟨primed, one, sane, hi⟩ := h.jump
  have page : c.p.ram 0xB5 ≤ 1 := by rw [one]; decide
  have play := h.sound.play
  have f : Steer.FitP c.p.ram := .of_whole h.wide (by decide) h.sound.aloft.toAiry (fun _ => by rw [primed.word]; decide) page fun z => by rw [one] at z; exact absurd z (by decide)
  have x := Steer.primed_seen hn h.roamed.entry h.sound f h.roamed.herd primed one sane h.laid.map hi
  have P : Perch 0 c.p.ram := ⟨fun _ => .inr (.inr primed), page, .inl primed, sane⟩
  have pc := h.placed.2
  have y := h.laid.goes_awaits play.mode play.freeze play.size ((P.ready h.sound.aloft h.wide.hale (by rw [play.mode]; decide) h.land).1 play.size) (by omega)
  have hq := h.roamed.clock
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨rfl, E, e⟩ := x.2 m c' t
  obtain ⟨_, _, _, L⟩ := y.2 1 c' t
  refine ⟨rfl, ?_⟩
  have map (e8 : c'.p.ram 0x0E = 8) : Laid c' := by
    rcases L with (e | e) | e | L
    · rw [e8] at e; exact absurd e (by decide)
    · rw [e8] at e; exact absurd e (by decide)
    · rw [e8] at e; exact absurd e.1 (by decide)
    · exact L.1
  have T := h.timed (by rw [play.mode]; decide) (by rw [play.mode]; decide) t E.ram.mem.base.2.1
  have shoved (e8 : c'.p.ram 0x0E = 8) : Steer.Shoved c'.p.ram :=
    (h.sights play (by omega) t e8).elim (fun s => h.shoved.drift s.still.drift) fun s => Steer.shoved_step (by decide) h.wide s play.size play.mode
  have lock (e8 : c'.p.ram 0x0E = 8) (page : c'.p.ram 0xB5 ≤ 1) : c'.p.ram 0x723 = 0 := by
    rcases h.sights play (by omega) t e8 with s | s
    · exact s.lock.trans h.lock
    · exact s.lock.elim (·.trans h.lock) fun k => absurd (UInt8.le_trans k.2 page) (by decide)
  cases e with
  | hurt H o => exact .inl (.hurt ⟨by omega, E, H⟩ o)
  | leaves d => exact .inl (.leaves d)
  | holds d =>
    rcases L with (e | e) | e | ⟨_, _, _, e | ⟨e | e | e, _⟩, _⟩
    all_goals first | (rcases d with d | d <;> (rw [e] at d; exact absurd d (by decide))) | (rcases d with d | d <;> (rw [e.1] at d; exact absurd d (by decide)))
  | paused s same =>
    have e8 := s.play.mode
    have p : placeR c'.p.ram = placeR c.p.ram := same.dist.2.2
    have b : c'.p.ram 0xB5 = 1 := (same _ (by decide)).trans one
    have B : Bare n (q + 1) c' := ⟨⟨by omega, E, h.roamed.herd.same fun a ha => same a (foe_cells a ha)⟩, map e8, h.whole8 play (by omega) t (by omega), T.1, T.2⟩
    have w : Waits c'.p.ram := ⟨primed.same fun i hi => same i (by revert i; decide), b, by rw [same.readX]; exact sane, by rw [p]; exact hi⟩
    exact .inr ⟨B, s, w, shoved e8, lock e8 (by rw [b]; decide)⟩
  | goes s v K A j H g =>
    have e8 := s.play.mode
    have near : placeR c'.p.ram ≤ placeR c.p.ram + 767 := g.elim (fun g => by omega) fun g => g.most
    have him : Him (n + 1) (q + 1) c' := ⟨⟨by omega, E, H⟩, map e8, s.aloft, v, A.high, h.whole8 play (by omega) t (by omega), T.1, T.2⟩
    exact .inl (.on ⟨n + 1, .inr rfl, {
      toFree := ⟨him, s.play, s.quiet⟩
      way := {
        arc := A
        pulled := .inl j
        coming := fun _ _ => K
        drift := fun f => absurd j (Arcs.fresh_not_jumped f)
        ahead := ahead_far (by omega)
        shoved := shoved e8
        left := by omega
        lock := lock e8 v.page } }⟩)

/-- He is left of pixel 3040, so the tick does not end at the pole. -/
theorem Leapt.no_grab (h : Leapt n q c) (t : Tick oneOne c m c') : ¬ (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) := by
  have ⟨primed, one, sane, hi⟩ := h.jump
  have play := h.sound.play
  have P : Perch 0 c.p.ram := ⟨fun _ => .inr (.inr primed), by rw [one]; decide, .inl primed, sane⟩
  have pc := h.placed.2
  obtain ⟨_, _, _, L⟩ := (h.laid.goes_awaits play.mode play.freeze play.size ((P.ready h.sound.aloft h.wide.hale (by rw [play.mode]; decide) h.land).1 play.size) (by omega)).2 m c' t
  intro d
  rcases L with (e | e) | e | ⟨_, _, _, e | ⟨e | e | e, _⟩, _⟩
  all_goals first | (rcases d with d | d <;> (rw [e] at d; exact absurd d (by decide))) | (rcases d with d | d <;> (rw [e.1] at d; exact absurd d (by decide)))

#print axioms Leapt.next
#print axioms Leapt.no_grab
end Smb.Level.Surface.Common
