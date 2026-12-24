import Smb.Level.Surface.WideGrabs
import Smb.Level.Surface.UnitGrab

/-!
# Small Mario from pixel 3155 to the grab, from what one tick does

`grab_leg` is the hypothesis `G` of `short_stretch_by`. Everything about one tick that is not proved here is in ONE structure, `Strides X P G`: a tick from normal control is paused, or a
frame of the path, or the frame of the grab, or it stops him (`Arrested`), or he goes into a pipe or a hole. It is asked for only before charge 1416 and with `$756` = 0.
`P k q c` counts the frames that were not paused: whatever is known after `k` of them. It is a parameter, so that `Steer.Track` fits, or `Steer.Trail`, or a path with `Soon.Fit`; all that is
asked of it is that a grab at `$A2` or lower comes after 8 of them or more (`ninth`). What is proved here:

* safety, the area `last` and the game timer over such a tick (`Nearing.next`), wherever he is;
* a grab at `$A2` or lower comes 9 moves of `$77F` or more after the start, and one higher up counts with the wait `w` that is still to come, 8 or more;
* he stops (he grows, or he dies): then he is `Stage Never 1262`, and 40 more frames lead to a node of `Rest` (`halted_rest`);
* from charge 1416 on the end is far enough away, whatever he does (`late_rest`).
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit
open Smb.Bound.Sweep (Aligned)
open Smb.Level.Room (Sinking)

variable {X G : Cls} {P : Nat → Cls} {q : Nat} {c c' : Plan.Core}

/-! ## Between two ticks -/

/-- What the area `last` and the clock say between two ticks, up to the pole and behind the grab. -/
structure Timely (q : Nat) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  up : c.p.ram 0x759 = 0
  untouched : Untouched c.p.ram
  clock : 10000 ≤ left c.p.ram + q
  units : 38793 ≤ left c.p.ram + 24 * q

/-- He is small and in normal control, and nothing stands still. -/
structure Calm8 (r : Ram) : Prop where
  engine : r 0x0E = 8
  timer : r 0x747 = 0
  small : r 0x756 = 0

structure Nearing (q : Nat) (c : Plan.Core) : Prop extends Timely q c where
  calm : Calm8 c.p.ram

/-- **He is stopped**: he grows, or he dies. `Hale` and the numbers are what a frame of `near` says of such a state. -/
structure Arrested (c : Plan.Core) : Prop where
  state : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2
  low : 2683 ≤ Scroll.screen c.p.ram
  high : Scroll.screen c.p.ram ≤ 3826
  /-- Pixel 3195 or less. -/
  how : (c.p.ram 0x0E = 9 ∨ c.p.ram 0x0E = 0xC) ∧ Hale c.p.ram ∧ c.p.ram 0x747 = 0xFF ∧ c.p.ram 0x70B = 0 ∧ Stride.pace c.p.ram ≤ 40 * 256 + 640 * 1262 ∨
    c.p.ram 0x0E = 0xB ∧ c.p.ram 0x756 = 0

/-- **One tick from normal control by the pole**, `k` frames after the start. `G` is whatever is known behind the frame of the grab. -/
inductive Strode (P : Nat → Cls) (G : Cls) (k q : Nat) (c c' : Plan.Core) : Prop
  | paused (calm : Calm8 c'.p.ram) (along : P k (q + 1) c')
  /-- A frame of the path. That `$09` changes says that it was not paused. -/
  | goes (turn : c'.p.ram 0x09 ≠ c.p.ram 0x09) (calm : Calm8 c'.p.ram) (along : P (k + 1) (q + 1) c')
  /-- He takes hold; `$0E` = 5 if he is at the foot of the pole at once. -/
  | grabs (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) (free : c'.p.ram 0x747 = 0) (ninth : 0xA2 ≤ c'.p.ram 0xCE → 8 ≤ k) (behind : G (q + 1) c')
  | halts (h : Arrested c')
  /-- Into a pipe or a hole. -/
  | leaves (h : c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 6)

/-- **What is asked of the frames**, before charge 1416. -/
structure Strides (X : Cls) (P : Nat → Cls) (G : Cls) : Prop where
  tick : ∀ {k q c c'}, 1246 ≤ q → q < 1416 → Nearing q c → X q c → P k q c → Tick oneOne c 1 c' → Strode P G k q c c'

/-- Behind the frame of the grab. -/
structure Clings (q : Nat) (c : Plan.Core) : Prop extends Timely q c where
  on : c.p.ram 0x0E = 4 ∨ c.p.ram 0x0E = 5
  free : c.p.ram 0x747 = 0

/-! ## The clock over a tick -/

theorem clock24' {r : Ram} (h : Untouched r) : (r 0x787).toNat ≤ 24 := clock24 h.timer.clock

theorem Timely.hundred (h : Timely q c) (hq : q < 1910) : 100 ≤ count c.p.ram := by
  have := clock24' h.untouched
  have := h.clock
  unfold Play.left at this; omega

theorem Nearing.idle (h : Nearing q c) : ¬ Busy c.p.ram := by rintro (e | e) <;> rw [h.calm.engine] at e <;> cases e

/-- **One tick, wherever he is.** -/
theorem Nearing.next (h : Nearing q c) (hq : q < 1910) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Timely (q + 1) c' ∧ (c'.p.ram 0x0E = 3 → Sinking c') := by
  have un := h.untouched
  have h100 := h.toTimely.hundred hq
  have e5 : c.p.ram 0x0E ≠ 5 := by rw [h.calm.engine]; decide
  have x := roam_frame h.entry (.cons (by simp [VS.mem, h.calm.engine]) (.cons (by simp [VS.mem, un.task]) .nil))
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  obtain ⟨b, sk⟩ := e.ram
  have play := b.mem.base.2.1
  have e' : Entry last.Between c' := { e with ram := b }
  have al' : Aligned c' := e.aligned x.1 t (by simpa [VS.mem] using VS.sub_sound last_flags (b.mem.glob 0x1FD))
  have un' := Area.untouched_next last_fits h.entry un h.idle t play
  have runs := (Area.clock_runs last_fits h.entry un.timer un.task e5 (tick_of main_spec t) play).2.2.2
  have up' := Area.clock_up last_fits h.entry un.timer un.task e5 (by omega) h.up (tick_of main_spec t) play
  have a := h.clock
  have b' := h.units
  have T : Timely (q + 1) c' := ⟨e', al', up', un', by unfold Play.left at a ⊢; omega, by unfold Play.left at b' ⊢; omega⟩
  refine ⟨n1, T, fun e3 => sinking e' sk e3 un' up' ?_⟩
  have := clock24' un'
  have := T.clock
  unfold Play.left at this; omega

/-! ## The exits -/

theorem Timely.dead (h : Timely q c) (hq : 1246 ≤ q) (e : c.p.ram 0x0E = 6) : Rest X q c :=
  ⟨.dead, by show 163 ≤ q; omega, ⟨h.entry, h.aligned, e, h.up⟩, .inr (by omega)⟩
theorem Timely.sunk (h : Timely q c) (hq : 1246 ≤ q) (s : Sinking c) : Rest X q c := sink_node s h.untouched.timer (by omega) (by have := h.clock; omega)

/-- **From charge 1416 on** he may do what he likes: 1416 + 354 + 140 = 1910. -/
theorem late_rest : Leg oneOne 1910 (fun q c => 1416 ≤ q ∧ Nearing q c) (Rest X) := by
  refine Leg.of_inv (fun q c => 1416 ≤ q ∧ ClosingOf 10000 Ending q c) (fun q c ⟨hq, h⟩ => ?_) (fun q c hq h => (ending_bides.next hq h.2.ending).1)
    fun q c n c' hq ⟨lo, h⟩ t lt => ?_
  · have k := clock24' h.untouched
    have l := h.clock
    have e : ¬ Busy c.p.ram := h.idle
    refine ⟨hq, h.entry, h.aligned, h.up, by rw [h.calm.engine]; decide,
      ⟨Area.ending_entry last_fits h.entry h.untouched.timer.toTimed, fun _ => h.untouched.timer.clock, ?_, h.untouched.stage q⟩, fun _ => ⟨h.untouched, l⟩⟩
    unfold Play.left at l; omega
  · obtain rfl : n = 1 := ((ending_bides.next hq h.ending).2 n c' t).1
    rcases ((h.next (by decide) ending_bides (by decide) lt).2 1 c' t).2 with x | p | x
    · exact .inl ⟨by omega, x⟩
    · exact .inr (close_exit (L := 10000) (by omega) (.inr (by decide)) (.inl p))
    · exact .inr (close_exit (L := 10000) (by omega) (.inr (by decide)) (.inr x))

theorem near_stopped : (([9, 0xB, 0xC] : List UInt8).all fun u => (gAt near.G 0x0E).mem u) = true := by native_decide

theorem Arrested.engine (h : Arrested c) : c.p.ram 0x0E ∈ ([9, 0xB, 0xC] : List UInt8) := by
  rcases h.how with ⟨e | e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> decide

/-- He is where the frames of `near` can go on with him. -/
theorem Arrested.stage (h : Arrested c) (t : Timely q c) : Stage Never 1262 c ∧ ¬ Down c.p.ram := by
  obtain ⟨b, g, l⟩ := near_but t.entry.ram.mem h.state t.untouched.task
  have en : Entry near.Between c := { t.entry with ram := ⟨⟨b, fun a => by
    by_cases e : a = 0x0E
    · rw [e]; exact List.all_eq_true.1 near_stopped _ h.engine
    · exact g a e, l⟩, t.entry.ram.two, t.entry.ram.decimal⟩ }
  have b : Before Never 1262 c.p.ram := by
    rcases h.how with ⟨e, g, u, z, p⟩ | d
    · exact idle_of g e u z p
    · exact .inr (.inl d)
  refine ⟨.second ⟨en, t.aligned, b, h.low, h.high⟩, ?_⟩
  have := h.engine
  rintro (e | e) <;> rw [e] at this <;> exact absurd this (by decide)

/-- **From where he is stopped**: 40 frames later he is short of the pole and late, or he is dead or in the pipe. -/
theorem halted_rest (A : CarriedOn X) : Leg oneOne 1910 (fun q c => 1246 ≤ q ∧ Timely q c ∧ Arrested c ∧ X q c) (Rest X) := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, hq, t, h, x⟩
  obtain ⟨s, dn⟩ := h.stage t
  have a := t.clock
  have b := t.units
  refine (onward_never walk_checks near_checks A (c₀.p.ram 0x762) 1910 q₀ 1262 (9624 - left c₀.p.ram) (by decide) (by omega)).mono (fun _ _ h => h)
    (fun q c hq ⟨k, h1, h2, p, y⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, dn, ⟨⟨t.untouched.timer, t.untouched.task, by omega⟩, t.up, rfl, t.untouched⟩, x⟩
  have l := p.ticking.left
  rcases y with ⟨e, s, dn, y⟩ | f | f
  · exact ⟨.late, s.near.1, s.near.2, by omega, p.pole, p.up, dn, y, s.timer, by omega, by omega, s.hither dn (by decide)⟩
  · exact ⟨.dead, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact sink_node (f.sinking p (by omega)) p.ticking.timer (by omega) (by omega)

/-! ## The leg -/

/-- **`GrippedBy` behind the frame of the grab**, `k` moves after move `N`. -/
theorem gripped_from {N E M k w : Nat} (h : Nearing q c) (hq : q < 1910) (ph : Tied (N + k) E M q c.p.ram) (hk : 8 ≤ k + w) (t : Tick oneOne c 1 c')
    (play : c'.p.ram 0x772 = 3) (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) : GrippedBy w N E M (q + 1) c'.p.ram := by
  have un := h.untouched
  obtain ⟨m, _, e⟩ := Area.grab last_fits h.entry un.timer.toTimed h.idle un.task h.calm.timer ph.phased.small (h.toTimely.hundred hq) t play
    (by rw [h.calm.engine]; decide) on
  obtain ⟨n, h1, h2, h3, h4⟩ := ph
  have := clock24' un
  unfold Play.left at h4
  exact ⟨n + 1, by omega, by omega, by rw [m, h3]; rfl, by omega⟩

/-- At pixel 3155. -/
theorem short_nearing (h : ShortWith X q c) : 1246 ≤ q ∧ Nearing q c := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨n, n1, n2, _, n4⟩, h10⟩, _⟩ := h
  exact ⟨h1, ⟨h2.widen near_last_area, h3, h5, h4, h10, by omega⟩, h6, h7, h8⟩

/-- **`grab_leg` for a start of which `Z` is known as well.** -/
theorem grab_leg_with {Z : Cls} {Onto : Nat → Cls} (A : CarriedOn X) (F : Strides X P G) (start : ∀ {q c}, ShortWith X q c → Z q c → P 0 q c)
    (low : ∀ {q c}, Clings q c → X q c → G q c → 0xA2 ≤ c.p.ram 0xCE → Onto 0 q c)
    (high : ∀ {q c}, Clings q c → X q c → G q c → c.p.ram 0xCE < 0xA2 → ∃ w, 8 ≤ w ∧ Onto w q c) (N E M : Nat) :
    Leg oneOne 1910 (fun q c => (ShortWith X q c ∧ Z q c) ∧ Tied N E M q c.p.ram) fun q c => (∃ w, Onto w q c ∧ GrippedBy w N E M q c.p.ram) ∨ Rest X q c := by
  let On : Cls := fun q c => (∃ w, Onto w q c ∧ GrippedBy w N E M q c.p.ram) ∨ Rest X q c
  let B : Cls := fun q c => (1416 ≤ q ∧ Nearing q c) ∨ (1246 ≤ q ∧ Timely q c ∧ Arrested c ∧ X q c)
  let I : Cls := fun q c => 1246 ≤ q ∧ q < 1416 ∧ Nearing q c ∧ X q c ∧ ∃ k, P k q c ∧ Tied (N + k) E M q c.p.ram
  have tail : Leg oneOne 1910 B On := (late_rest.or (halted_rest A)).mono (fun _ _ h => h) fun _ _ _ h => .inr h
  have main : Leg oneOne 1910 I On := by
    refine Leg.comp (B := B) (Leg.of_inv I (fun _ _ h => h) (fun q c hq h => (h.2.2.1.next hq).1) fun q c n c' hq ⟨lo, hi, h, x, k, tr, ph⟩ t lt => ?_) tail
    obtain ⟨rfl, T, sk⟩ := (h.next hq).2 n c' t
    have play := T.entry.ram.mem.base.2.1
    have x' : X (q + 1) c' := A.next x (by unfold Gone Leaves; rw [h.calm.engine]; decide) t
    have ph' := Area.tied last_fits h.entry h.untouched.timer h.idle h.untouched.task h.calm.timer (h.toTimely.hundred hq) ph t play
    -- still in normal control
    have on (k' : Nat) (ca : Calm8 c'.p.ram) (tr' : P k' (q + 1) c') (ph' : Tied (N + k') E M (q + 1) c'.p.ram) : I (q + 1) c' ∨ B (q + 1) c' ∨ On (q + 1) c' := by
      by_cases l : q + 1 < 1416
      · exact .inl ⟨by omega, l, ⟨T, ca⟩, x', k', tr', ph'⟩
      · exact .inr (.inl (.inl ⟨by omega, T, ca⟩))
    cases F.tick lo hi h x tr t with
    | paused ca al => exact on k ca al (ph'.elim (fun h => h.mono (by omega) (Nat.le_refl _)) (·.2))
    | goes turn ca al => exact on (k + 1) ca al (ph'.resolve_right fun h => turn h.1)
    | grabs o4 free ninth g =>
      refine .inr (.inr (.inl ?_))
      by_cases y : c'.p.ram 0xCE < 0xA2
      · obtain ⟨w, hw, o⟩ := high ⟨T, o4, free⟩ x' g y
        exact ⟨w, o, gripped_from h hq ph (by omega) t play o4⟩
      · exact ⟨0, low ⟨T, o4, free⟩ x' g (UInt8.not_lt.1 y), gripped_from h hq ph (by have := ninth (UInt8.not_lt.1 y); omega) t play o4⟩
    | halts s => exact .inr (.inl (.inr ⟨by omega, T, s, x'⟩))
    | leaves e =>
      rcases e with e | e
      · exact .inr (.inr (.inr (T.sunk (by omega) (sk e))))
      · exact .inr (.inr (.inr (T.dead (by omega) e)))
  refine (main.or tail).mono (fun q c ⟨⟨s, z⟩, ph⟩ => ?_) fun _ _ _ h => h
  obtain ⟨lo, h⟩ := short_nearing s
  by_cases l : q < 1416
  · exact .inl ⟨lo, l, h, s.2.2, 0, start s z, ph⟩
  · exact .inr (.inl ⟨by omega, h⟩)

/-- **The hypothesis `G` of `short_stretch_by`.** -/
theorem grab_leg {Onto : Nat → Cls} (A : CarriedOn X) (F : Strides X P G) (start : ∀ {q c}, ShortWith X q c → P 0 q c)
    (low : ∀ {q c}, Clings q c → X q c → G q c → 0xA2 ≤ c.p.ram 0xCE → Onto 0 q c)
    (high : ∀ {q c}, Clings q c → X q c → G q c → c.p.ram 0xCE < 0xA2 → ∃ w, 8 ≤ w ∧ Onto w q c) :
    ∀ N E M, Leg oneOne 1910 (fun q c => ShortWith X q c ∧ Tied N E M q c.p.ram) fun q c => (∃ w, Onto w q c ∧ GrippedBy w N E M q c.p.ram) ∨ Rest X q c :=
  fun N E M => (grab_leg_with (Z := fun _ _ => True) A F (fun s _ => start s) low high N E M).mono (fun _ _ h => ⟨⟨h.1, trivial⟩, h.2⟩) fun _ _ _ h => h

/-- Small Mario's leg `L` of `bound_1943_of_legs`, from the frames up to the grab and the way from there to `Door`. -/
theorem short_of_strides {Onto : Nat → Cls} (A : CarriedOn X) (F : Strides X P G) (start : ∀ {q c}, ShortWith X q c → P 0 q c)
    (low : ∀ {q c}, Clings q c → X q c → G q c → 0xA2 ≤ c.p.ram 0xCE → Onto 0 q c)
    (high : ∀ {q c}, Clings q c → X q c → G q c → c.p.ram 0xCE < 0xA2 → ∃ w, 8 ≤ w ∧ Onto w q c)
    (D : ∀ w N E k, Leg oneOne 1910 (fun q c => Onto w q c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 125 + w) E q c.p.ram ∨ Rest X q c) : Leg oneOne 1910 (ShortWith X) (Rest X) :=
  short_stretch_by (grab_leg A F start low high) D

#print axioms grab_leg_with
#print axioms grab_leg
#print axioms short_of_strides
end Smb.Level.Surface.Wide
