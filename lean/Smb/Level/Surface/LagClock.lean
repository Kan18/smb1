import Smb.Level.Surface.LagTicks
import Smb.Level.Surface.CommonBase
import Smb.Level.Play.ClockSettle
import Smb.Level.Room.UnitTick

/-!
# The clock and the movements together, from the exit pipe on

`Clocked2`: what `Remains.late` and `Remains.small` need of the way from the exit pipe.

* `OnTime q r`: he has made `m` movements at most (`Paced`), and it is charge `m + 1055` or later; or he is small and has never been hurt, and `$77F` has moved `996 + m` times or more, and the timer says so too.
* `Settled r`: `$77F` is `$14` at most, or he is still so far to the left that it will be when he gets to the pole.

`clocked_next`: a tick keeps it, as `Carried.next` asks. `clocked_start`: at the exit pipe.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Level.Surface.Steer (pipe block)
open Smb.Level.Surface.Wide (Gait spotOf)
open Smb.Level.Play.Lag (Slow)

variable {n q m B : Nat} {c c' : Plan.Core} {r r' : Ram}

/-! ## What is carried -/

/-- `m` movements behind the exit pipe. -/
def OnTime (q : Nat) (r : Ram) : Prop :=
  ∃ m, m + 1055 ≤ q ∧ Paced m r ∨ (r 0x0E = 8 ∧ r 0x756 = 0) ∧ (Gait r ∧ Slow pipe block m (spotOf r)) ∧ Tied (996 + m) 19 10043 q r

/-- How far to the right he may be with `w` frames missing: 896 for each of them, and 25472 for the frames of an injury, once. While he is hurt `$77F` may stand still. -/
def Behind (w : Nat) (r : Ram) : Prop :=
  r 0x0E = 8 ∧ placeR r + 896 * w ≤ 767360 + (if r 0x756 = 0 then 25472 else 0) ∨ (r 0x0E = 0xA ∧ r 0x756 = 0) ∧ Stride.pace r + 640 * steps r + 896 * w ≤ 792832
def Settled (r : Ram) : Prop := ∃ w, Settling w r ∧ (w = 0 ∨ Behind w r)

/-- **What is carried.** -/
def Clocked2 : Smb.Level.Cls := fun q c => OnTime q c.p.ram ∧ Settled c.p.ram

/-! ## `$77F` settles -/

/-- An injury does not take him further than `reach` says, with its own place for `B`. -/
theorem sick_potential (V : Void.Bare c.p.ram) (hB : B < 801280) (hq : q < 1415) (h : Sick Raised B n q c) (t : Tick oneOne c 1 c') (e : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) :
    c'.p.ram 0x0E = 8 ∧ placeR c'.p.ram ≤ Stride.pace c.p.ram + 640 * steps c.p.ram ∨ c'.p.ram 0x0E = 0xA ∧ Stride.pace c'.p.ram + 640 * steps c'.p.ram ≤ Stride.pace c.p.ram + 640 * steps c.p.ram := by
  have dies (d : Dying c') : False := by have d := d.does; rcases e with e | e <;> rw [e] at d <;> exact absurd d (by decide)
  have r0 : Stride.pace c.p.ram + 640 * steps c.p.ram ≤ B := h.sore.1.reach
  have put {b : Nat} (h : Sore Raised b n q c) : Sore Raised (Stride.pace c.p.ram + 640 * steps c.p.ram) n q c :=
    ⟨h.toBare, h.task, h.size, h.hts, by show Stride.pace c.p.ram + 640 * steps c.p.ram ≤ Stride.pace c.p.ram + 640 * steps c.p.ram; omega, h.shoved, h.lock, h.blink, h.stomps⟩
  rcases h with h | h | h
  · have h : Struck Raised _ n q c := ⟨put h.toSore, h.count⟩
    cases ((h.tick raised_heights (by omega)).2 1 c' t).2 with
    | on h' _ _ => exact .inr ⟨h'.task, h'.reach⟩
    | runs h' _ _ _ => exact .inr ⟨h'.task, h'.reach⟩
    | dying d => exact (dies d).elim
  · have h : Ached Raised _ n q c := ⟨put h.toSore, h.count⟩
    cases ((h.tick raised_heights (by omega) (by show _ < 806912 + 640; omega) V).2 1 c' t).2 with
    | on h' _ => exact .inr ⟨h'.task, h'.reach⟩
    | last h' _ => exact .inr ⟨h'.task, h'.reach⟩
    | dying d => exact (dies d).elim
  · have h : Healing Raised _ n q c := ⟨put h.toSore, h.count⟩
    cases ((h.tick raised_heights (by omega)).2 1 c' t).2 with
    | free _ s _ _ _ d _ =>
      have p := (Wide.dist_drift d).2.2
      have := h.placed.1
      exact .inl ⟨s.play.mode, by omega⟩
    | grows _ d => rcases d with d | d <;> rcases e with e | e <;> rw [e] at d <;> exact absurd d (by decide)
    | paused h' _ => exact .inr ⟨h'.task, h'.reach⟩
    | dying d => exact (dies d).elim

/-- It is a frame of play. -/
theorem bare_plays (b : Bare n q c) (hq : q < 1416) (lv : ¬ Leaves c.p.ram) (t : Tick oneOne c 1 c') : c'.p.ram 0x772 = 3 :=
  ((late_frame (by have := b.roamed.clock; omega) b.roamed.entry ((roam_or_leaves b.roamed.entry.ram).resolve_left lv) b.roamed.herd).2 1 c' t).2.ram.1.mem.base.2.1

theorem settled_next (V : Void.Bare c.p.ram) (hB : B < 801280) (hq : q < 1415) (h : Calm n q c ∨ Sick Raised B n q c)
    (H : c.p.ram 0x0E = 8 → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c') (t : Tick oneOne c 1 c') (e : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) (P : Settled c.p.ram) : Settled c'.p.ram := by
  have b : Bare n q c := h.elim (·.bare) (·.sore.1.toBare)
  have m : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 0xA := h.imp (·.play.mode) (·.does)
  have on := bare_plays b (by omega) (by unfold Leaves; rcases m with m | m <;> rw [m] <;> decide) t
  have ck := (Area.clock_tick last_fits b.entry b.untouched.timer.toTimed b.untouched.task (by rcases m with m | m <;> rw [m] <;> decide) (tick_of main_spec t) on).2
  obtain ⟨w, s, l⟩ := P
  rcases h with h | h
  · -- normal control
    have play := h.play
    have l : w = 0 ∨ placeR c.p.ram + 896 * w ≤ 767360 + (if c.p.ram 0x756 = 0 then 25472 else 0) := l.imp id fun l => l.elim (·.2) fun k => absurd (k.1.1.symm.trans play.mode) (by decide)
    have small (z : c.p.ram 0x756 = 0) := calm_small b (by omega) play z t on e
    have sight : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := by
      rcases h with h | h
      · rcases e with e | e
        · exact h.sights t e
        · obtain ⟨_, k⟩ := H play.mode e; exact h.sights_hit t k.sore.1.lock
      · exact h.sights t
    -- one frame less, or he has not moved
    have two : ∃ v, Settling v c'.p.ram ∧ (v = 0 ∨ placeR c'.p.ram + 896 * v ≤ 767360 + (if c.p.ram 0x756 = 0 then 25472 else 0)) := by
      have far := (sight_near b play sight).1
      cases ck with
      | paused a k =>
        refine ⟨w, s.same a, l.imp id fun l => ?_⟩
        rcases sight with x | x
        · have := (Wide.dist_drift x.still.drift).2.2; omega
        · have x := x.count; rw [k] at x
          exact absurd x (by generalize c.p.ram 9 = u; bv_decide)
      | frozen _ k => rw [play.freeze] at k; exact absurd k (by decide)
      | moved a =>
        refine ⟨w - 1, s.tick a, ?_⟩
        by_cases z : w - 1 = 0
        · exact .inl z
        · exact .inr (by have := l.resolve_left (by omega); omega)
    obtain ⟨v, s, l⟩ := two
    refine ⟨v, s, l.imp id fun l => ?_⟩
    by_cases z : c.p.ram 0x756 = 0
    · obtain ⟨e8, z'⟩ := small z
      rw [if_pos z] at l
      exact .inl ⟨e8, by rw [if_pos z']; exact l⟩
    · rw [if_neg z] at l
      rcases e with e | e
      · exact .inl ⟨e, by split <;> omega⟩
      · obtain ⟨_, k⟩ := H play.mode e
        have := k.sore.1.placed.2
        have : steps c'.p.ram ≤ 39 := by have := (c'.p.ram 0x747).toNat_lt; unfold steps; omega
        have nr := k.near (by omega)
        have far := (sight_near b play sight).2
        exact .inr ⟨⟨e, struck_small b play (by omega) t e⟩, by omega⟩
  · -- hurt
    have l : w = 0 ∨ c.p.ram 0x756 = 0 ∧ Stride.pace c.p.ram + 640 * steps c.p.ram + 896 * w ≤ 792832 :=
      l.imp id fun l => l.elim (fun k => absurd (k.1.symm.trans h.does) (by decide)) fun k => ⟨k.1.2, k.2⟩
    have s' : Settling w c'.p.ram := by
      cases ck with
      | paused a _ => exact s.same a
      | frozen a _ => exact s.same a
      | moved a => exact (s.tick a).mono (by omega)
    refine ⟨w, s', l.imp id fun ⟨z, l⟩ => ?_⟩
    obtain ⟨S, u⟩ := h.sore
    have near := h.near (by omega)
    have z' := sore_small S.toBare S.task u S.size (by omega) z t e
    rcases sick_potential V hB hq h t e with ⟨e, p⟩ | ⟨e, p⟩
    · exact .inl ⟨e, by rw [if_pos z']; omega⟩
    · exact .inr ⟨⟨e, z'⟩, by omega⟩

/-! ## The clock -/

theorem on_time_next (V : Void.Bare c.p.ram) (hB : B < 801280) (hq : q < 1415) (h : Path n q c ∨ Sick Raised B n q c ∨ Leapt n q c) (K : Path n q c → Charted c.p.ram)
    (H : c.p.ram 0x0E = 8 → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c') (t : Tick oneOne c 1 c') (e : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) (P : OnTime q c.p.ram) : OnTime (q + 1) c'.p.ram := by
  obtain ⟨m, ⟨l, P⟩ | ⟨⟨e8, z6⟩, ⟨G, l⟩, T⟩⟩ := P
  · exact ⟨m + 1, .inl ⟨by omega, paced_tick hB hq h K V H t e P⟩⟩
  have h : Calm n q c := by
    rcases h with h | h | h
    · exact .inl h
    · exact absurd (h.does.symm.trans e8) (by decide)
    · exact .inr h
  have b := h.bare
  have play := h.play
  have on := bare_plays b (by omega) (by unfold Leaves; rw [e8]; decide) t
  have small := calm_small b (by omega) play z6 t on e
  obtain ⟨g, x⟩ := calm_tick (C := pipe) rfl h (by have := b.roamed.clock; omega) K t small.1 G l
  have T' := Area.tied last_fits b.entry b.untouched.timer (by unfold Busy; rw [e8]; decide) b.untouched.task play.freeze (b.hundred (by omega)) T t on
  rcases T' with T' | ⟨k, T'⟩
  · refine ⟨m + 1, .inr ⟨small, ⟨g, x.elim (fun x => x.2.mono (by omega)) (·.2)⟩, T'.mono (by omega) (by omega)⟩⟩
  · rcases x with ⟨_, x⟩ | ⟨x, _⟩
    · exact ⟨m, .inr ⟨small, ⟨g, x⟩, T'⟩⟩
    · have x := x.count; rw [k] at x
      exact absurd x (by generalize c.p.ram 9 = u; bv_decide)

/-! ## The class -/

theorem clocked_start (d : Unit.Departs q c.p.ram) (h : Risen c) (s : 1055 ≤ q ∨ c.p.ram 0x756 = 0) : Clocked2 q c := by
  have e8 : c.p.ram 0x0E = 8 := h.cells (by decide)
  refine ⟨⟨0, ?_⟩, 109, .start _, .inr (.inl ⟨e8, by rw [h.place]; split <;> omega⟩)⟩
  by_cases l : 1055 ≤ q
  · exact .inl ⟨by omega, paced_start h e8⟩
  · exact .inr ⟨⟨e8, s.resolve_left l⟩, lag_start h, d.paced.resolve_left l⟩

/-- **`Carried.next`.** -/
theorem clocked_next (hB : B < 801280) (hq : q < 1415) (b : Base q c) (s : Clocked2 q c) (h : Path n q c ∨ Sick Raised B n q c ∨ Leapt n q c) (K : Path n q c → Charted c.p.ram)
    (H : c.p.ram 0x0E = 8 → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c') (t : Tick oneOne c 1 c') (e : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) : Clocked2 (q + 1) c' := by
  have two : Calm n q c ∨ Sick Raised B n q c := by
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  exact ⟨on_time_next b.1.bare hB hq h K H t e s.1, settled_next b.1.bare hB hq two H t e s.2⟩

/-- **The clock is carried.** -/
theorem clocked_carried (hB : B < 801280) : Carried B Clocked2 :=
  ⟨fun a d r => clocked_start d r d.small, fun hq b s x K H t o => clocked_next hB hq b s x K H t o⟩

#print axioms clocked_carried
end Smb.Level.Surface.Common
