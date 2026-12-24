import Smb.Level.Surface.Common
import Smb.Level.Surface.LaidReady
import Smb.Level.Surface.EdgeComing
import Smb.Level.Surface.PerchClass
import Smb.Level.Surface.AcheFrame
import Smb.Level.Play.AcheTimers
import Smb.Level.Surface.WakeSound
import Smb.Level.Surface.WakeFree
import Smb.Level.Surface.WakeSpared

/-!
# The common class while he is hurt

`Bare n q c`: what `Him` says beside his heights: the enemies, the map, where the screen stands, the timers. `Sore Hts B n q c`: that, and he is hurt (`$0E` = `$A`), with the picture's count in step (`Size`), his heights
as a parameter `Hts`, and his place as a potential: what is left of the injury cannot take him past `B` (`reach`). Three modes, by `$747`:

* `Struck` (`CommonStruck.lean`), `$FF` to `$F1`: he lies where he was hit.
* `Ached`, `$F0` to `$CA`: his own routine runs in the next frame. `Ached.tick`: a tick ends in `Ached` or `Healing`, or he is dying, as the time is up. Nothing else: `$0E` is `$A` or `$B` behind it (`Laid.hurts`).
* `Healing`, `$C9`: the next frame ends it. `Healing.tick`: he is in normal control again (`Bare` and `Playing`), or he was hit at once, or he is dying; or the frame was paused.

`Heights Hts` is what is asked of the heights. `n` goes up by one in every tick, paused or not: it is a bound of the goombas' movements. `Bare.him` puts `Him` together again.

**The place.** He moves in 39 frames only, `$F0` to `$CA`, by 640 (2.5 pixels) at most in each, pushes included (`Wide.ache_pace`). `Laid.hurts` goes to pixel 3152, so `B` can be 807551 at most, and he can be hit at `pace`
782591 or less, just left of pixel 3057 (`reach_max`).
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Skies (High)
open Smb.Level.Surface.Soon

/-! ## The level's numbers -/

/-- Pixel 3152, in 1/256: as far as `Laid.hurts` goes. -/
abbrev hurtLane : Nat := 806912
/-- He gains at most this much in one of the frames in which he moves. -/
abbrev gain : Nat := 640
/-- The frames that are left in which he moves. -/
def steps (r : Ram) : Nat := min (r 0x747).toNat 0xF0 - 0xC9
theorem steps_all {r : Ram} (h : 0xF0 ≤ (r 0x747).toNat) : steps r = 39 := by unfold steps; omega
/-- The largest `B` is `hurtLane` + 639, and with it he can be hit up to here. -/
theorem reach_max : hurtLane + 639 = 807551 ∧ 807551 - gain * 39 = 782591 ∧ 782592 = 3057 * 256 := by decide

variable {n q m B : Nat} {c c' : Plan.Core} {Hts : Nat → Ram → Prop} {Ok : Ram → Prop}

/-! ## The class -/

/-- **`Him` without his heights.** -/
structure Bare (n q : Nat) (c : Plan.Core) : Prop where
  roamed : Roamed 1015 n q c
  laid : Laid c
  wide : Wide.Whole 3162 c.p.ram
  untouched : Untouched c.p.ram
  time : 4515 ≤ Play.left c.p.ram + q

theorem Him.bare (h : Him n q c) : Bare n q c := ⟨h.roamed, h.laid, h.wide, h.untouched, h.time⟩
theorem Bare.him (h : Bare n q c) (a : Falling.Aloft c.p.ram) (v : Steer.Rove c.p.ram) (t : High c.p.ram) : Him n q c := ⟨h.roamed, h.laid, a, v, t, h.wide, h.untouched, h.time⟩

/-- **He is hurt.** -/
structure Sore (Hts : Nat → Ram → Prop) (B n q : Nat) (c : Plan.Core) : Prop extends Bare n q c where
  task : c.p.ram 0x0E = 0xA
  /-- The change of size has not begun or is over, or its count `$70D` keeps up with `$747`. -/
  size : Size 0xF0 c.p.ram
  hts : Hts n c.p.ram
  /-- `pace` is his place, or up to 2 pixels more at the screen's left edge (`Bare.placed`). -/
  reach : Stride.pace c.p.ram + gain * steps c.p.ram ≤ B
  shoved : Steer.Shoved c.p.ram
  /-- Nobody has touched the pole. -/
  lock : c.p.ram 0x723 = 0
  /-- `$79E` and the stomps' count: set by the hit, and the timers stand still (`Area.aching_timers`). -/
  blink : c.p.ram 0x79E = 8
  stomps : c.p.ram 0x791 = 0
/-- **In the next frame his own routine runs.** -/
structure Ached (Hts : Nat → Ram → Prop) (B n q : Nat) (c : Plan.Core) : Prop extends Sore Hts B n q c where
  count : Play.within 0xCA 0xF0 (c.p.ram 0x747) = true
/-- **The next frame ends it.** -/
structure Healing (Hts : Nat → Ram → Prop) (B n q : Nat) (c : Plan.Core) : Prop extends Sore Hts B n q c where
  count : c.p.ram 0x747 = 0xC9

/-- **What is asked of his heights.** `n` bounds the goombas' movements. `Ok` is what may be asked of the map in front of his routine. -/
structure Heights (Hts : Nat → Ram → Prop) (B : Nat) (Ok : Ram → Prop) : Prop where
  airy : ∀ {n : Nat} {r : Ram}, Hts n r → Falling.Airy r
  page : ∀ {n : Nat} {r : Ram}, Hts n r → r 0xB5 ≤ 1
  /-- Where he is behind his routine. `Upright` gives it (`Upright.ready`), but is not true of who was hit on the floor. -/
  ready : ∀ {n : Nat} {r : Ram}, Hts n r → Hale r → r 0x0E = 0xA → r 0x74E ≠ 0 → Readied r
  /-- A frame that leaves him alone: it is paused, or he lies. -/
  same : ∀ {n : Nat} {r r' : Ram}, Resting r r' → Hts n r → Hts (n + 1) r'
  /-- A tick with his routine that leaves him hurt. The frame is not paused. -/
  next : ∀ {n q : Nat} {c c' : Plan.Core}, Ached Hts B n q c → q < 1416 → n ≤ 401 → Ok c.p.ram → Stride.pace c.p.ram < hurtLane → Tick oneOne c 1 c' → c'.p.ram 0x0E = 0xA → c'.p.ram 9 = c.p.ram 9 + 1 → Hts (n + 1) c'.p.ram

/-! ## What all these frames have -/

theorem Bare.entry (h : Bare n q c) : Entry last.Between c := h.laid.ride.near.1.widen near_last_area
theorem Bare.hundred (h : Bare n q c) (hq : q < 1910) : 100 ≤ count c.p.ram := by
  have := Wide.clock24' h.untouched
  have := h.time
  unfold Play.left at this; omega
theorem Bare.timed (h : Bare n q c) (e5 : c.p.ram 0x0E ≠ 5) (e6 : c.p.ram 0x0E ≠ 6) (t : Tick oneOne c 1 c') (play : c'.p.ram 0x772 = 3) :
    Untouched c'.p.ram ∧ 4515 ≤ Play.left c'.p.ram + (q + 1) := by
  have u := h.untouched
  have := h.time
  have r := (Area.clock_runs last_fits h.entry u.timer u.task e5 (tick_of main_spec t) play).2.2.2
  exact ⟨Area.untouched_next last_fits h.entry u (fun k => k.elim e5 e6) t play, by unfold Play.left at *; omega⟩

/-- His place and `pace`. -/
theorem Bare.placed (h : Bare n q c) : placeR c.p.ram ≤ Stride.pace c.p.ram ∧ (Stride.pace c.p.ram : Int) ≤ placeR c.p.ram + 512 := by
  have l := h.wide.low; have u := h.wide.high
  exact Wide.pace_place h.wide.hale.firm.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)

theorem Bare.land (h : Bare n q c) : c.p.ram 0x74E ≠ 0 := by
  have k : (gAt last.G 0x74E).sub (.set [1]) = true := by native_decide
  have : c.p.ram 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound k (h.entry.ram.mem.glob 0x74E)
  rw [this]; decide

theorem stood_paused {r r' : Ram} (h : Shrink.Paused r r') : Idle.Stood r r' :=
  ⟨fun a ha => h a ((by decide : ∀ a ∈ Idle.standing, a ∈ Shrink.idleM.held) a ha), h _ (by decide), .inl (h _ (by decide)), fun _ => h _ (by decide), .inl (h _ (by decide))⟩

/-- The enemies, the timers and the picture's count behind a tick. -/
theorem Sore.goes (h : Sore Hts B n q c) (hq : q < 1910) (lo : 0xC9 ≤ (c.p.ram 0x747).toNat) (t : Tick oneOne c 1 c') :
    Roamed 1015 (n + 1) (q + 1) c' ∧ OnMap c' ∧ 4515 ≤ Play.left c'.p.ram + (q + 1) ∧ (c'.p.ram 0x0E = 0xA → Size 0xF0 c'.p.ram) := by
  have eA := h.task
  have ne {v : UInt8} (hv : 0xA ≠ v) : c.p.ram 0x0E ≠ v := fun e => hv (eA.symm.trans e)
  have lv : ¬ Leaves c.p.ram := by unfold Leaves; exact fun k => k.elim (ne (by decide)) (·.elim (ne (by decide)) (ne (by decide)))
  have hn := h.roamed.clock
  have e := ((late_frame (by omega) h.roamed.entry ((roam_or_leaves h.roamed.entry.ram).resolve_left lv) h.roamed.herd).2 1 c' t).2
  have R : Roamed 1015 (n + 1) (q + 1) c' := ⟨by omega, { e with ram := e.ram.1 }, e.ram.2.herd h.roamed.herd⟩
  have T := h.timed (ne (by decide)) (ne (by decide)) t R.entry.ram.mem.base.2.1
  refine ⟨R, OnMap.next ⟨h.entry, h.untouched⟩ lv t, T.2, fun e => ?_⟩
  have x := ((Area.counts last_fits h.entry h.untouched.timer.toTimed h.untouched.task (h.hundred (by omega)) (.inr (.inr ⟨eA, lo, h.size⟩)) fun _ _ => h.laid.hale.firm.falls).2 1 c' t).2.ram.2
  rcases x with ⟨k, _⟩ | z | k | k | k | k
  · rcases k with ⟨k, _⟩ | ⟨k, _⟩ | ⟨_, _, k⟩
    · rw [e] at k; exact absurd k (by decide)
    · rw [e] at k; exact absurd k (by decide)
    · exact k
  · exact .inl z
  all_goals rw [e] at k; exact absurd k (by decide)

theorem Sore.small (h : Sore Hts B n q c) : c.p.ram 0x70B = 0 ∨ c.p.ram 0x70B = 1 := h.size.imp id (·.1)

/-! ## His routine runs -/

/-- **How a tick from `Ached` ends.** -/
inductive AchedEnds (Hts : Nat → Ram → Prop) (B n q : Nat) (c c' : Plan.Core) : Prop
  | on (h : Ached Hts B (n + 1) (q + 1) c') (kept : Wake.Kept 3162 c.p.ram c'.p.ram)
  | last (h : Healing Hts B (n + 1) (q + 1) c') (kept : Wake.Kept 3162 c.p.ram c'.p.ram)
  /-- The time is up. -/
  | dying (h : Dying c')

/-- **One tick while he is hurt and his routine runs**: with `reach` he is left of pixel 3152 in every one of them. -/
theorem Ached.tick (G : Heights Hts B Ok) (h : Ached Hts B n q c) (hq : q < 1416) (hB : B < hurtLane + gain) (ok : Ok c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ AchedEnds Hts B n q c c' := by
  have few : n ≤ 401 := by have := h.roamed.clock; omega
  have W := h.wide
  have rng := within_iff.1 h.count
  simp only [show (0xCA : UInt8).toNat = 202 from rfl, show (0xF0 : UInt8).toNat = 240 from rfl] at rng
  have reach : Stride.pace c.p.ram + 640 * steps c.p.ram ≤ B := h.reach
  have hB : B < 806912 + 640 := hB
  have st : steps c.p.ram = (c.p.ram 0x747).toNat - 201 := by unfold steps; omega
  have left' : Stride.pace c.p.ram < 806912 := by omega
  have left : Stride.pace c.p.ram < hurtLane := left'
  have pl := h.placed.1
  have x := h.laid.readied ⟨h.task, h.count⟩ h.small (G.ready h.hts h.laid.hale h.task h.land) left
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨rfl, _, _, _, k⟩ := x.2 m c' t
  refine ⟨rfl, ?_⟩
  obtain ⟨R, M, T, S⟩ := h.goes (by omega) (by omega) t
  rcases k with ⟨e, _⟩ | ⟨L, e, _⟩
  · exact .dying ⟨e, M.entry, M.untouched⟩
  have K := ((Wake.hurt_whole (p := 3162) (by decide) h.entry h.untouched (h.hundred (by omega)) W h.task h.count h.small).2 1 c' t).2 e (.inr (by omega))
  -- paused, or he has moved
  have two : Hts (n + 1) c'.p.ram ∧ ((c'.p.ram 0x747 = c.p.ram 0x747 ∧ Stride.pace c'.p.ram = Stride.pace c.p.ram) ∨ (c'.p.ram 0x747).toNat + 1 = (c.p.ram 0x747).toNat) := by
    have a := ((Area.aches last_fits h.entry h.untouched.timer.toTimed h.untouched.task (h.hundred (by omega)) ⟨h.task, h.small, h.count, h.laid.hale.firm.falls⟩).2 1 c' t).2.ram.2
    rcases a.move e with p | v
    · have s := stood_paused p
      exact ⟨G.same (resting_paused p) h.hts, .inl ⟨p _ (by decide), s.drift.pace⟩⟩
    · exact ⟨G.next h hq few ok left t e v.count, .inr (v.timer)⟩
  have reach' : Stride.pace c'.p.ram + 640 * steps c'.p.ram ≤ B := by
    have g := K.gain
    unfold steps at *
    rcases two.2 with ⟨u, p⟩ | u
    · rw [u, p]; exact reach
    · omega
  have tm := Area.aching_timers last_fits h.entry h.untouched.timer.toTimed h.untouched.task t (h.hundred (by omega)) h.task (UInt8.le_iff_toNat_le.2 rng.1)
  have lock' : c'.p.ram 0x723 = 0 := K.lock.elim (·.trans h.lock) fun k => absurd (UInt8.le_trans k.2 (G.page two.1)) (by decide)
  have B' : Sore Hts B (n + 1) (q + 1) c' := ⟨⟨R, L, K.whole, M.untouched, T⟩, e, S e, two.1, reach', K.shoved h.shoved, lock', tm.1.trans h.blink, tm.2.trans h.stomps⟩
  have seven : (c'.p.ram 0x747).toNat = (c.p.ram 0x747).toNat ∨ (c'.p.ram 0x747).toNat + 1 = (c.p.ram 0x747).toNat := two.2.imp (fun k => congrArg _ k.1) id
  by_cases last : (c'.p.ram 0x747).toNat = 0xC9
  · exact .last ⟨B', UInt8.toNat_inj.1 last⟩ K
  · exact .on ⟨B', within_iff.2 ⟨by show 202 ≤ _; omega, by show _ ≤ 240; omega⟩⟩ K

/-! ## It ends -/

/-- **How a tick from `Healing` ends.** -/
inductive HealingEnds (Hts : Nat → Ram → Prop) (B n q : Nat) (c c' : Plan.Core) : Prop
  /-- In normal control again. `Tossed`: his height cells are as they were, or he has just stomped a goomba. `leap`: a jump that waits remembers where it started. -/
  | free (h : Bare (n + 1) (q + 1) c') (sound : Falling.Sound c'.p.ram) (toss : Steer.Tossed c.p.ram c'.p.ram) (lock : c'.p.ram 0x723 = 0) (kept : Wake.Kept 3162 c.p.ram c'.p.ram) (drift : Drift c.p.ram c'.p.ram)
      (leap : ∀ i ∈ Wake.leapC, c'.p.ram i = c.p.ram i)
  /-- He took a power-up. No enemy hurts him, as `$79E` is still 8. -/
  | grows (h : Bare (n + 1) (q + 1) c') (does : c'.p.ram 0x0E = 9 ∨ c'.p.ram 0x0E = 0xC) (count : c'.p.ram 0x747 = 0xFF) (size : c'.p.ram 0x70B = 0)
      (kept : Wake.Kept 3162 c.p.ram c'.p.ram) (drift : Drift c.p.ram c'.p.ram)
  | paused (h : Healing Hts B (n + 1) (q + 1) c') (kept : Wake.Kept 3162 c.p.ram c'.p.ram)
  | dying (h : Dying c')

/-- **The tick that ends an injury**, wherever he is. -/
theorem Healing.tick (G : Heights Hts B Ok) (h : Healing Hts B n q c) (hq : q < 1910) : Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ HealingEnds Hts B n q c c' := by
  have seven : (c.p.ram 0x747).toNat = 0xC9 := by rw [h.count]; rfl
  have z : c.p.ram 0x70B = 0 := Shrink.Counting.done (.inr (.inr ⟨h.task, by omega, h.size⟩)) (.inr (.inr ⟨h.task, by omega⟩))
  have x := h.laid.lies (lying_of (.inr (.inr (.inr ⟨h.task, h.count⟩))))
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨rfl, _, _, k⟩ := x.2 m c' t
  refine ⟨rfl, ?_⟩
  obtain ⟨R, M, T, S⟩ := h.goes hq (by omega) t
  rcases k with ⟨e, _⟩ | ⟨L, D, does⟩
  · exact .dying ⟨e, M.entry, M.untouched⟩
  have K := ((Wake.hurt_ends (p := 3162) (by decide) h.entry h.wide h.task h.count z h.untouched.task).2 1 c' t).2.2
  have b' : Bare (n + 1) (q + 1) c' := ⟨R, L, K.whole, M.untouched, T⟩
  obtain ⟨calm, leap⟩ := Wake.spared_tick Wake.spared_ok h.entry h.task h.count z h.untouched.task h.blink 1 c' t
  rcases ((Wake.wake_frame Wake.hurt_ok h.entry h.task h.count z h.untouched.task).2 1 c' t).2.2 with ⟨_, s, u⟩ | w
  · have e := s.task.trans h.task
    have doze := calm.resolve_right fun k => by rw [e] at k; exact absurd k (by decide)
    refine .paused ⟨⟨b', e, S e, G.same ⟨s, .inl doze.same⟩ h.hts, ?_, K.shoved h.shoved, (s.cells _ (by decide)).trans h.lock, doze.blink, (s.cells _ (by decide)).trans h.stomps⟩, u⟩ K
    have r := h.reach
    unfold steps at r ⊢
    rw [u, D.pace]; rw [h.count] at r; exact r
  · obtain ⟨w, b⟩ := w.engine
    rcases w with ⟨e, u⟩ | ⟨e, u⟩
    · have k := ((Steer.wake_sound (by have := h.roamed.clock; omega) h.roamed.entry h.task h.count z h.roamed.herd ⟨G.airy h.hts, h.laid.hale.firm.falls.state⟩ h.stomps).2 1 c' t).2.ram.2
      rcases k with k | ⟨_, k | ⟨k, w⟩⟩
      · exact absurd ((k 0x0E (by native_decide)).trans h.task) (by rw [e]; decide)
      · exact absurd e k.ne
      · have page : c'.p.ram 0xB5 = c.p.ram 0xB5 := w.elim (fun w => w _ (by decide)) fun w => w.1 _ (by decide) (by decide)
        exact .free b' k w (K.lock.elim (·.trans h.lock) fun k => absurd (UInt8.le_trans k.2 (by rw [page]; exact G.page h.hts)) (by decide)) K D leap
    · refine .grows b' ?_ u b K D
      simp only [List.mem_cons, List.not_mem_nil, or_false] at does
      rcases does with d | d | d | d
      · rw [d] at e; exact absurd e (by decide)
      · exact .inl d
      · rcases calm with k | k
        · exact absurd (k.count.symm.trans u) (by decide)
        · rw [d] at k; exact absurd k (by decide)
      · exact .inr d

#print axioms Ached.tick
#print axioms Healing.tick
end Smb.Level.Surface.Common
