import Smb.Level.Surface.LagKept
import Smb.Level.Surface.LagHurt
import Smb.Level.Surface.LagSmall
import Smb.Level.Surface.CommonHeal

/-!
# Who has the screen far behind him comes late: a tick from any mode

`Paced m r`: he has made `m` movements at most, in the sense of `Lag`: in normal control `Slow` on the course `pipe`, or he has been hurt on the way: then he is small, and it is `Slow` on the course `sore`, with 6 movements
less; while he is hurt it is `Ailing`. `paced_tick`: a tick from `Path`, `Sick` or `Leapt` into normal control or an injury keeps it with one movement more. `calm_tick`: from normal control into normal control, a paused
frame is no movement.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Steer (pipe block)
open Smb.Level.Surface.Wide (Gait spotOf spotAt sore Ailing slow_frame frame_whole drift_ease)
open Smb.Level.Play.Lag (Slow Sharp Course slowOk)

variable {n q m B : Nat} {c c' : Plan.Core} {r r' : Ram}

/-- **He has made `m` movements at most.** -/
def Paced (m : Nat) (r : Ram) : Prop :=
  Gait r ∧ (r 0x0E = 8 ∧ (Slow pipe block m (spotOf r) ∨ r 0x756 = 0 ∧ Slow sore block (m + 6) (spotOf r)) ∨ r 0x0E = 0xA ∧ r 0x756 = 0 ∧ Ailing m r)

/-! ## From normal control -/

/-- **Left of pixel 3061** a push does not matter. -/
theorem open_tick {C : Course} (hw : C.wall = 3060) (h : Bare n q c) (play : Falling.Playing c.p.ram) (lock : c.p.ram 0x723 = 0) (s : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram)
    (left : placeR c'.p.ram < 783616) (G : Gait c.p.ram) (l : Slow C block m (spotOf c.p.ram)) :
    Gait c'.p.ram ∧ (SightStill c.p.ram c'.p.ram ∧ Slow C block m (spotOf c'.p.ram) ∨ SightMove c.p.ram c'.p.ram ∧ Slow C block (m + 1) (spotOf c'.p.ram)) := by
  obtain ⟨e8, z7, z⟩ := play
  rcases s with s | s
  · exact (lag_still s G l).imp id fun u => .inl ⟨s, u⟩
  · have W := h.wide
    have wl := W.low; have wh := W.high
    have world : (hc c.p.ram).L < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)
    have rd := W.seen.read W.hale.firm.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)
    obtain ⟨g, u⟩ := slow_frame (C := C) (P := block) (by rw [hw]; decide) s.toSeeCore W.hale z e8 world (by omega) rd G lock (fun _ _ _ => .inr (.inl (by rw [hw]; omega))) l
    exact ⟨g, .inr ⟨s, u⟩⟩

/-- A frame takes him 896 at most to either side. -/
theorem sight_near (h : Bare n q c) (play : Falling.Playing c.p.ram) (s : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram) : placeR c'.p.ram ≤ placeR c.p.ram + 896 ∧ placeR c.p.ram ≤ placeR c'.p.ram + 896 := by
  obtain ⟨e8, z7, z⟩ := play
  rcases s with s | s
  · have := (Wide.dist_drift s.still.drift).2.2; omega
  · have W := h.wide
    have wl := W.low; have wh := W.high
    have world : (hc c.p.ram).L < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)
    have rd := W.seen.read W.hale.firm.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega)
    obtain ⟨_, a, d, R, ⟨_, _, pa⟩, _, _, _, _, _, k⟩ := frame_whole s.toSeeCore W.hale z e8 world (by omega) rd
    have := R.right; have := R.left
    rcases k with k | k <;> omega

/-- `Path.sights`, into an injury too: he has not touched the pole. -/
theorem Path.sights_hit (h : Path n q c) (t : Tick oneOne c m c') (e : c'.p.ram 0x723 = 0) : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := by
  obtain ⟨e8r, z7, z⟩ := h.play
  have W := h.wide
  have hs := W.high
  have el := screen_left c.p.ram
  by_cases hi : placeR c.p.ram < 807040
  · rcases h.laid.ride with ⟨g, a, b⟩ | g
    · exact Wide.walk_sight g.entry W.hale e8r z7 z (W.short (by decide) hi) a b (by omega) t
    · exact Wide.near_sight g.entry W.hale e8r z7 z (W.short (by decide) hi) g.low (by omega) t
  · have left := h.way.left
    obtain ⟨_, x⟩ := Grip.last_whole (p := 3162) (by decide) h.entry W e8r z7 z h.way.lock h.untouched.task (by omega) (h.laid.far W (by show 807040 ≤ _; omega))
    rcases (x m c' t).2.2 with ⟨_, _, g⟩ | g
    · cases g with
      | still s _ _ _ => exact .inl s
      | move s _ _ _ _ => exact .inr s
    · exact absurd (e.symm.trans g.lock) (by decide)

theorem Leapt.sights (h : Leapt n q c) (t : Tick oneOne c m c') : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := by
  obtain ⟨e8r, z7, z⟩ := h.sound.play
  have W := h.wide
  have hs := W.high
  have el := screen_left c.p.ram
  have hi : placeR c.p.ram < 807040 := by have k : placeR c.p.ram < 778240 := h.jump.left; omega
  rcases h.laid.ride with ⟨g, a, b⟩ | g
  · exact Wide.walk_sight g.entry W.hale e8r z7 z (W.short (by decide) hi) a b (by omega) t
  · exact Wide.near_sight g.entry W.hale e8r z7 z (W.short (by decide) hi) g.low (by omega) t

/-- **Normal control**: `Path`, or a jump that waits. -/
def Calm (n q : Nat) (c : Plan.Core) : Prop := Path n q c ∨ Leapt n q c
theorem Calm.bare (h : Calm n q c) : Bare n q c := h.elim (·.toHim.bare) (·.toBare)
theorem Calm.play (h : Calm n q c) : Falling.Playing c.p.ram := h.elim (·.play) (·.sound.play)
theorem Calm.lock (h : Calm n q c) : c.p.ram 0x723 = 0 := h.elim (·.way.lock) (·.lock)

/-- **From normal control into normal control**: a paused frame, or a movement. For either course. -/
theorem calm_tick {C : Course} (hw : C.wall = 3060) (h : Calm n q c) (hn : n ≤ 5000) (K : Path n q c → Charted c.p.ram) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8) (G : Gait c.p.ram) (l : Slow C block m (spotOf c.p.ram)) :
    Gait c'.p.ram ∧ (SightStill c.p.ram c'.p.ram ∧ Slow C block m (spotOf c'.p.ram) ∨ SightMove c.p.ram c'.p.ram ∧ Slow C block (m + 1) (spotOf c'.p.ram)) := by
  rcases h with h | h
  · exact lag_tick hw h hn (K h) t e8 G l
  · have s := h.sights t
    have := sight_near h.toBare h.sound.play s
    have := h.jump.left
    exact open_tick hw h.toBare h.sound.play h.lock s (by omega) G l

/-- **A small Mario in normal control** is not hurt, and stays small. -/
theorem calm_small (h : Bare n q c) (hq : q < 1910) (play : Falling.Playing c.p.ram) (z6 : c.p.ram 0x756 = 0) (t : Tick oneOne c 1 c') (on : c'.p.ram 0x772 = 3) (e : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) :
    c'.p.ram 0x0E = 8 ∧ c'.p.ram 0x756 = 0 := by
  rcases Area.small_hit last_fits h.entry h.untouched.timer.toTimed h.untouched.task t on (h.hundred hq) play.mode play.freeze z6 with k | k
  · rcases e with e | e
    · exact ⟨e, k.2.2⟩
    · have k := k.1; rw [e] at k; exact absurd k (by decide)
  · have k := k.1
    rcases e with e | e <;> rw [e] at k <;> exact absurd k (by decide)

/-! ## While he is hurt -/

/-- `Ailing` is about these cells. -/
theorem aching_same (h : ∀ i ∈ ([0x6D, 0x86, 0x400, 0x71A, 0x71C, 0x785, 0x57, 0x705, 0x33, 0x45, 0x700, 0x703] : List UInt16), r' i = r i)
    (u : r' 0x747 = r 0x747 ∨ 205 ≤ (r 0x747).toNat ∧ 205 ≤ (r' 0x747).toNat) (l : Ailing m r) : Ailing m r' := by
  have e := (spot_same h).1
  rcases u with u | ⟨u, u'⟩
  · unfold Ailing Wide.pain Wide.held at *
    rw [u, h 0x785 (by decide), e]
    have a (k : Nat) : spotAt r' k = spotAt r k := by
      have x := congrArg (fun s : Lag.Spot => { s with k := k }) e; exact x
    rw [a]; exact l
  · exact .inl ⟨u', by rw [e]; exact l.elim (·.2) fun k => by omega⟩

theorem Sick.sore (h : Sick Raised B n q c) : Sore Raised B n q c ∧ 201 ≤ (c.p.ram 0x747).toNat := by
  rcases h with h | h | h
  · exact ⟨h.toSore, Nat.le_trans (by decide) (within_iff.1 h.count).1⟩
  · exact ⟨h.toSore, Nat.le_trans (by decide) (within_iff.1 h.count).1⟩
  · exact ⟨h.toSore, by rw [h.count]; decide⟩
theorem Sick.near (h : Sick Raised B n q c) (hq : q < 1417) : placeR c.p.ram < 777216 := by
  obtain ⟨h, u⟩ := h.sore
  exact h.hts.near (by have := h.roamed.clock; omega) (UInt8.le_iff_toNat_le.2 u)

/-- **A tick while he is hurt**, as long as he is. -/
theorem ached_tick (V : Void.Bare c.p.ram) (hB : B < 801280) (hq : q < 1415) (h : Sick Raised B n q c) (t : Tick oneOne c 1 c') (e : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) (P : Paced m c.p.ram) :
    Paced (m + 1) c'.p.ram := by
  obtain ⟨S, u⟩ := h.sore
  obtain ⟨G, P⟩ := P
  obtain ⟨eA, z6, l⟩ := P.resolve_left fun k => absurd (k.1.symm.trans S.task) (by decide)
  have near := h.near (by omega)
  have z6' := sore_small S.toBare S.task u S.size (by omega) z6 t e
  have dies (d : Dying c') : False := by have d := d.does; rcases e with e | e <;> rw [e] at d <;> exact absurd d (by decide)
  have stood {x : Nat} (T : Idle.Stood c.p.ram c'.p.ram) (uu : c'.p.ram 0x747 = c.p.ram 0x747 ∨ 205 ≤ (c.p.ram 0x747).toNat ∧ 205 ≤ (c'.p.ram 0x747).toNat) (l : Ailing x c.p.ram) : Gait c'.p.ram ∧ Ailing x c'.p.ram :=
    have k : ∀ i ∈ ([0x6D, 0x86, 0x400, 0x71A, 0x71C, 0x785, 0x57, 0x705, 0x33, 0x45, 0x700, 0x703] : List UInt16), c'.p.ram i = c.p.ram i := fun i hi => T.cells i (by revert i; decide)
    ⟨(spot_same k).2 G, aching_same k uu l⟩
  have up {r : Ram} (l : Ailing m r) : Ailing (m + 1) r := l.imp (fun k => ⟨k.1, k.2.mono (by omega)⟩) fun k => ⟨k.1, k.2.mono (by omega)⟩
  rcases h with h | h | h
  · -- he lies
    have a := (within_iff.1 h.count).1
    have a : 241 ≤ (c.p.ram 0x747).toNat := a
    have go (h' : Sore Raised B (n + 1) (q + 1) c') (a' : 205 ≤ (c'.p.ram 0x747).toNat) (T : Idle.Stood c.p.ram c'.p.ram) : Paced (m + 1) c'.p.ram :=
      have x := stood T (.inr ⟨by omega, a'⟩) l
      ⟨x.1, .inr ⟨h'.task, z6', up x.2⟩⟩
    cases ((h.tick raised_heights (by omega)).2 1 c' t).2 with
    | on h' _ T => exact go h'.toSore (Nat.le_trans (by decide) (within_iff.1 h'.count).1) T
    | runs h' k _ T => exact go h'.toSore (by rw [k]; decide) T
    | dying d => exact (dies d).elim
  · -- his routine runs
    have rng := within_iff.1 h.count
    simp only [show (0xCA : UInt8).toNat = 202 from rfl, show (0xF0 : UInt8).toNat = 240 from rfl] at rng
    have go (h' : Sick Raised B (n + 1) (q + 1) c') : Paced (m + 1) c'.p.ram := by
      have near' := h'.near (by omega)
      have a := ((Area.aches last_fits h.entry h.untouched.timer.toTimed h.untouched.task (h.hundred (by omega)) ⟨h.task, h.small, h.count, h.laid.hale.firm.falls⟩).2 1 c' t).2.ram.2
      rcases a.move h'.does with p | v
      · have x := stood (stood_paused p) (.inl (p _ (by decide))) l
        exact ⟨x.1, .inr ⟨h'.does, z6', up x.2⟩⟩
      · have x := l.move v (w := 3162) (by decide) h.wide h.task G h.lock (by omega) rng.1 fun k => by
          rcases h.hts.late with q | q | q
          · omega
          · exact q.1
          · omega
        exact ⟨x.1, .inr ⟨h'.does, z6', x.2⟩⟩
    cases ((h.tick raised_heights (by omega) (by show _ < 806912 + 640; omega) V).2 1 c' t).2 with
    | on h' => exact go (.inr (.inl h'))
    | last h' => exact go (.inr (.inr h'))
    | dying d => exact (dies d).elim
  · -- it ends
    have z : c.p.ram 0x70B = 0 := Shrink.Counting.done (.inr (.inr ⟨h.task, u, h.size⟩)) (.inr (.inr ⟨h.task, by rw [h.count]; decide⟩))
    have w := ((Wake.wake_frame Wake.hurt_ok h.entry h.task h.count z h.untouched.task).2 1 c' t).2.2
    rcases w with ⟨_, T, u'⟩ | w
    · have x := stood T (.inl (u'.trans h.count.symm)) l
      exact ⟨x.1, .inr ⟨T.task.trans h.task, z6', up x.2⟩⟩
    · have e8 : c'.p.ram 0x0E = 8 := e.resolve_right fun k => by
        rcases (Wake.spared_tick Wake.spared_ok h.entry h.task h.count z h.untouched.task h.blink 1 c' t).1 with d | d
        · rcases w.engine.1 with x | x
          · rw [k] at x; exact absurd x.1 (by decide)
          · exact absurd (d.count.symm.trans x.2) (by decide)
        · rw [k] at d; exact absurd d (by decide)
      obtain ⟨g, E⟩ := drift_ease w.drift G
      have s := (l.ends (by rw [h.count]; rfl)).ease (E _)
      rw [← w.side] at s
      exact ⟨g, .inl ⟨e8, .inr ⟨z6', s.mono (by omega)⟩⟩⟩

/-! ## Any tick -/

/-- **One tick, one movement at most**: from normal control or an injury into one of the two. `H`: who is hit is `Sick` (`Remains.hit`, `Remains.struck`). `K`, `V`: the map. -/
theorem paced_tick (hB : B < 801280) (hq : q < 1415) (h : Path n q c ∨ Sick Raised B n q c ∨ Leapt n q c) (K : Path n q c → Charted c.p.ram) (V : Void.Bare c.p.ram)
    (H : c.p.ram 0x0E = 8 → c'.p.ram 0x0E = 0xA → ∃ n', Sick Raised B n' (q + 1) c') (t : Tick oneOne c 1 c') (e : c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA) (P : Paced m c.p.ram) :
    Paced (m + 1) c'.p.ram := by
  have calm : Calm n q c ∨ Sick Raised B n q c := by rcases h with h | h | h; exact .inl (.inl h); exact .inr h; exact .inl (.inr h)
  refine calm.elim (fun h => ?_) fun h => ached_tick V hB hq h t e P
  have b := h.bare
  have play := h.play
  have hn : n ≤ 5000 := by have := b.roamed.clock; omega
  obtain ⟨G, P⟩ := P
  obtain ⟨_, l⟩ := P.resolve_right fun k => absurd (k.1.symm.trans play.mode) (by decide)
  have on : c'.p.ram 0x772 = 3 := by
    have ne {v : UInt8} (hv : 8 ≠ v) : c.p.ram 0x0E ≠ v := fun e => hv (play.mode.symm.trans e)
    have lv : ¬ Leaves c.p.ram := by unfold Leaves; exact fun k => k.elim (ne (by decide)) (·.elim (ne (by decide)) (ne (by decide)))
    exact ((late_frame (by have := b.roamed.clock; omega) b.roamed.entry ((roam_or_leaves b.roamed.entry.ram).resolve_left lv) b.roamed.herd).2 1 c' t).2.ram.1.mem.base.2.1
  by_cases e8 : c'.p.ram 0x0E = 8
  · rcases l with l | ⟨z6, l⟩
    · obtain ⟨g, x⟩ := calm_tick (C := pipe) rfl h hn K t e8 G l
      exact ⟨g, .inl ⟨e8, .inl (x.elim (fun x => x.2.mono (by omega)) (·.2))⟩⟩
    · obtain ⟨g, x⟩ := calm_tick (C := sore) rfl h hn K t e8 G l
      exact ⟨g, .inl ⟨e8, .inr ⟨(calm_small b (by omega) play z6 t on (.inl e8)).2, x.elim (fun x => x.2.mono (by omega)) (·.2.mono (by omega))⟩⟩⟩
  · -- he is hit
    have eA := e.resolve_left e8
    have l := l.resolve_right fun k => e8 (calm_small b (by omega) play k.1 t on (.inr eA)).1
    obtain ⟨n', h'⟩ := H play.mode eA
    have near := h'.near (by omega)
    have s : SightStill c.p.ram c'.p.ram ∨ SightMove c.p.ram c'.p.ram := h.elim (·.sights_hit t h'.sore.1.lock) (·.sights t)
    have far := (sight_near b play s).2
    obtain ⟨g, x⟩ := open_tick (C := pipe) rfl b play h.lock s (by omega) G l
    have seven := struck_count b play (by omega) t eA
    exact ⟨g, .inr ⟨eA, struck_small b play (by omega) t eA, .start (by rw [seven]; decide) (x.elim (fun x => x.2.mono (by omega)) (·.2))⟩⟩

theorem paced_start (h : Risen c) (e8 : c.p.ram 0x0E = 8) : Paced 0 c.p.ram := (lag_start h).imp id fun l => .inl ⟨e8, .inl l⟩

/-! ## What it says at the pole -/

theorem sore_ok : slowOk sore block 3158 0xB6A 304 = true := by native_decide
/-- **Whoever is at pixel 3158 with the screen's edge at `$B6A` or before** has made 298 movements at least, hurt or not. -/
theorem Paced.late (h : Paced m r) (e8 : r 0x0E = 8) (e : (hc r).L.toNat ≤ 0xB6A) (x : 256 * 3158 ≤ placeR r) : 298 ≤ m := by
  obtain ⟨_, l⟩ := h.2.resolve_right fun k => absurd (e8.symm.trans k.1) (by decide)
  have e : (spotOf r).l ≤ 0xB6A := by show ((hc r).L.toNat : Int) ≤ 2922; omega
  have x : 256 * 3158 ≤ (spotOf r).x := by show (256 * 3158 : Int) ≤ placeR r; omega
  rcases l with l | ⟨_, l⟩
  · have := Steer.late_near l e x; omega
  · have := l.late sore_ok e x; omega

#print axioms Paced.late
#print axioms calm_tick
#print axioms paced_tick
end Smb.Level.Surface.Common
