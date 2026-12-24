import Smb.Level.Surface.UnitPlaced
import Smb.Level.Play.FromSet
import Smb.Exec.LaunchStillOk
import Smb.Bound.SweepStandLeg

/-!
# From the exit pipe, with nothing beside him in the first frame

He comes out at rest at pixel 2616, and the first run that is not paused moves him by at most 16/256 of a pixel (`Standing.next`, from the sweep of `SweepStandLeg`). The
launch check from there (`still_ok`) says that 30 frames from rest lose him 10416 against 640 a frame, so that small, uninterrupted Mario is below pixel 3153 (place 807168)
after 231 of them (`Trail.place`). `trailed_way` and `herded_trailed` are `placed_way` and `herded_way` with that bound among what is carried.
-/
namespace Smb.Level.Surface.Unit
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface Smb.Exec.Launch
open Smb.Bound.Sweep (cart Aligned Fits standing Nudged stand_run)
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Level.Room (Risen safe_level)
open Smb.Level.Pipe (up_one)

/-! ## The first frame -/

/-- He stands on the exit pipe, and the game has been paused since. -/
structure Standing (c : Plan.Core) : Prop where
  code : Code cart c.p
  aligned : Aligned c
  fits : Fits standing c.p

private theorem arrival_stands : Smb.Bound.Sweep.Rise.arrival.sub standing = true := by native_decide
private theorem standing_nine : Smb.Bound.Sweep.eqByte standing.g 9 0x78 = true := by native_decide

theorem _root_.Smb.Level.Room.Risen.standing {c : Plan.Core} (h : Risen c) : Standing c := ⟨h.code, h.aligned, h.fits.mono arrival_stands⟩

theorem Standing.nine {c : Plan.Core} (h : Standing c) : c.p.ram 9 = 0x78 := h.fits.byte standing_nine

/-- **The first frame.** A paused run leaves him standing; behind another one he is at most 16/256 of a pixel further. -/
theorem Standing.next {c c' : Plan.Core} (h : Standing c) {m : Nat} (t : Tick oneOne c m c') :
    c'.p.ram 9 = c.p.ram 9 ∧ Standing c' ∨ c'.p.ram 9 ≠ c.p.ram 9 ∧ Nudged c'.p.ram := by
  obtain ⟨code, al, f | n⟩ := (stand_run h.code h.aligned h.fits).2 m c' (tick_pipe t)
  · have s : Standing c' := ⟨code, al, f⟩
    exact .inl ⟨s.nine.trans h.nine.symm, s⟩
  · exact .inr ⟨by rw [n.counter, h.nine]; decide, n⟩

theorem nudged_pace {r : Ram} (h : Nudged r) : 2614 * 256 ≤ pace r ∧ pace r ≤ 2616 * 256 + 16 := by
  obtain ⟨_, ⟨s1, s2⟩, p1, p2⟩ := h
  suffices w : (669184 : UInt32) ≤ q32 (hc r) ∧ q32 (hc r) ≤ 669712 from ⟨UInt32.le_iff_toNat_le.1 w.1, UInt32.le_iff_toNat_le.1 w.2⟩
  simp only [q32, HC.D, HC.L, HC.P, pos16, hc, s1, s2, p1]
  revert p2
  generalize r 0x400 = u
  generalize r 0x86 = v
  intro p2
  bv_decide

/-! ## Behind it -/

/-- His place in frame `n`, for a start that counts as frame 1031 and no push in the first frame. -/
def Still (n : Nat) (x : X) (p : Nat) : Prop := 1032 ≤ n ∧ FromSet (firstsX 16) framesStill goalStill (2616 * 256) 16 (n - 1032) x p

theorem still : Runner 3155 1262 Still := from_set still_ok (by decide) (by decide) (by decide)

/-- At frame 1262 he is below pixel 3153. -/
theorem Still.place {x : X} {p : Nat} (h : Still 1262 x p) : p < 807168 := h.2.short (by decide) (by decide)

theorem _root_.Smb.Level.Play.Before.swap {F G : Nat → X → Nat → Prop} {n : Nat} {r : Ram} (h : ∀ x, F n x (pace r) → G n x (pace r)) (b : Before F n r) :
    Before G n r := by
  rcases b with b | b | ⟨g, b | b | ⟨b8, b⟩⟩
  · exact .inl b
  · exact .inr (.inl b)
  · exact .inr (.inr ⟨g, .inl b⟩)
  · exact .inr (.inr ⟨g, .inr (.inl b)⟩)
  · exact .inr (.inr ⟨g, .inr (.inr ⟨b8, fun v hv => h _ (b.run v hv), b.timer, b.size, b.star⟩)⟩)

section
variable {F G : Nat → X → Nat → Prop} {n : Nat} {c c' : Plan.Core}

theorem _root_.Smb.Level.Surface.Stage.swap (s : Stage F n c) (h : ∀ x, F n x (pace c.p.ram) → G n x (pace c.p.ram)) : Stage G n c := by
  rcases s with ⟨g, l, m⟩ | g
  · exact .first ⟨g.entry, g.aligned, g.phase.swap h, g.low, g.high⟩ l m
  · exact .second ⟨g.entry, g.aligned, g.phase.swap h, g.low, g.high⟩

/-- From `Approach` to `Still`, one frame from the pipe. -/
theorem nudged_still (s : Stage Approach 1032 c) (h : Nudged c.p.ram) : Stage Still 1032 c := by
  obtain ⟨low, high⟩ := nudged_pace h
  refine s.swap fun x a => ⟨Nat.le_refl _, a.2.capped still_first still_ok high ?_⟩
  have e1 : frames366 = 27 := rfl
  have e2 : goal366 = 7295 := rfl
  omega

/-- Small and in normal control at frame 1262, he is below pixel 3153. -/
theorem still_place (s : Stage Still 1262 c) (e8 : c.p.ram 0x0E = 8) : pace c.p.ram < 807168 := by
  have go (b : Before Still 1262 c.p.ram) : pace c.p.ram < 807168 := by
    rcases b with (d | d) | d | ⟨_, d | ⟨_, d⟩ | ⟨_, d⟩⟩
    · rw [e8] at d; cases d
    · rw [e8] at d; cases d
    · rw [e8] at d; cases d.1
    · rcases d with d | d | d <;> (have := d.1; rw [e8] at this; cases this)
    · have p := d.pot; unfold Pot at p; omega
    · exact (d.run _ (.inl rfl)).place
  rcases s with ⟨g, _, _⟩ | g
  · exact go g.phase
  · exact go g.phase
end

/-! ## What is carried by the count of runs that are not paused -/

/-- As `Carried`, for a statement about the number `k` of runs since the exit pipe that were not paused, and small Mario (`$756` = 0). It holds when he comes out; a paused run keeps it for
`k`, another one leads to it for `k + 1`. -/
structure Counted (X : Nat → Cls) : Prop where
  start : ∀ {q : Nat} {c : Plan.Core}, 1015 ≤ q → Unit.Departs q c.p.ram → Risen c → c.p.ram 0x756 = 0 → X 0 q c
  stay : ∀ {k q c c'}, k < 231 → X k q c → Stage Approach (1031 + k) c → c.p.ram 0x0E = 8 → c.p.ram 0x756 = 0 → Tick oneOne c 1 c' → c'.p.ram 9 = c.p.ram 9 → X k (q + 1) c'
  next : ∀ {k q c c'}, k < 231 → X k q c → Stage Approach (1031 + k) c → c.p.ram 0x0E = 8 → c.p.ram 0x756 = 0 → Tick oneOne c 1 c' → c'.p.ram 9 = c.p.ram 9 + 1 →
    X (k + 1) (q + 1) c'

theorem Carried.counted {X : Cls} (h : Carried X) : Counted fun _ => X := ⟨fun a l b _ => h.start a l b, fun _ x _ e _ t _ => h.next x e t, fun _ x _ e _ t _ => h.next x e t⟩

theorem Counted.and {X Y : Nat → Cls} (h : Counted X) (h' : Counted Y) : Counted fun k q c => X k q c ∧ Y k q c :=
  ⟨fun a l b z => ⟨h.start a l b z, h'.start a l b z⟩, fun k x s e z t n => ⟨h.stay k x.1 s e z t n, h'.stay k x.2 s e z t n⟩,
    fun k x s e z t n => ⟨h.next k x.1 s e z t n, h'.next k x.2 s e z t n⟩⟩

/-- **`approach_with` for what depends on the count.** -/
theorem approach_counted {X : Nat → Cls} (C : Counted X) (o : UInt8) (T start k₀ N E M : Nat) (h0 : 1015 ≤ start) (hT : k₀ + T ≤ start + 7000) (hk₀ : k₀ ≤ 6124) (hP : 1055 ≤ start ∨ 996 ≤ N ∧ 19 ≤ E ∧ 10043 ≤ M) :
    Leg oneOne T (fun q c => start ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x762 = o ∧ 9624 ≤ left c.p.ram + k₀ ∧ Tied N E M q c.p.ram)
      fun q c => ∃ k j, X k q c ∧ k ≤ j ∧ start + j ≤ q ∧ k ≤ 231 ∧ Clocked o (k₀ + j) c.p.ram ∧ Tied (N + k) E M q c.p.ram ∧ Approached k c := by
  have K1 := walk_checks
  have K2 := near_checks
  refine Leg.of_inv (fun q c => ∃ k j, X k q c ∧ k ≤ j ∧ start + j ≤ q ∧ k < 231 ∧ Stage Approach (1031 + k) c ∧ c.p.ram 0x0E = 8 ∧ c.p.ram 0x756 = 0 ∧
      Clocked o (k₀ + j) c.p.ram ∧ Tied (N + k) E M q c.p.ram)
    (fun q c ⟨hq, h, s, e, t, ph⟩ => ?_) (fun q c _ ⟨k, j, _, _, _, hk, s, e8, _⟩ => ?_) fun q c m c' lt ⟨k, j, x0, kj, hq, hk, s, e8, z, p, ph⟩ t _ => ?_
  · obtain ⟨s', _, p⟩ := h.surface s t
    exact ⟨0, 0, C.start (by omega) (Unit.Tied.departs ph hq hP (by omega) (.inr s)) h s, Nat.le_refl _, hq, by decide, s', h.cells (by decide), s, e ▸ p, ph⟩
  · exact (s.next K1 K2 approaching (by decide) (by omega) (by rintro (e | e) <;> rw [e8] at e <;> cases e)).1
  have d : ¬ Down c.p.ram := by rintro (e | e) <;> rw [e8] at e <;> cases e
  obtain ⟨rfl, x⟩ := (s.next K1 K2 approaching (by decide) (by omega) d).2 m c' t
  have p' := s.clocked p (by omega) d t x
  have ph' := s.tied e8 p (by omega) ph t (next_play x)
  obtain ⟨_, _, z6⟩ := s.size walk_sizes near_sizes K1 K2 approaching (by decide) (by omega) e8 z t
  have z' (h : c'.p.ram 0x0E = 8) : c'.p.ram 0x756 = 0 := z6.resolve_right (by rw [h]; decide)
  rcases s.turn K1 K2 approaching (by decide) (by omega) e8 t with ⟨h9, e8'⟩ | ⟨h9, _⟩
  · exact .inl ⟨k, j + 1, C.stay hk x0 s e8 z t h9, by omega, by omega, hk, s.paused K1 K2 approaching (by decide) (by omega) e8 t h9, e8', z' e8', p',
      ph'.elim (fun h => h.mono (by omega) (Nat.le_refl _)) (·.2)⟩
  have ph' : Tied (N + (k + 1)) E M (q + 1) c'.p.ram := ph'.resolve_right fun h => up_one h.1 h9
  have out (h : Approached (k + 1) c') : ∃ k j, X k (q + 1) c' ∧ k ≤ j ∧ start + j ≤ q + 1 ∧ k ≤ 231 ∧ Clocked o (k₀ + j) c'.p.ram ∧
      Tied (N + k) E M (q + 1) c'.p.ram ∧ Approached k c' := ⟨k + 1, j + 1, C.next hk x0 s e8 z t h9, by omega, by omega, by omega, p', ph', h⟩
  rcases x with ⟨d', s'⟩ | f | f
  · by_cases e8' : c'.p.ram 0x0E = 8
    · by_cases last : k + 1 = 231
      · obtain rfl : k = 230 := by omega
        exact .inr (out (.inl ⟨rfl, s', d', .inl ⟨e8', z' e8'⟩⟩))
      · exact .inl ⟨k + 1, j + 1, C.next hk x0 s e8 z t h9, by omega, by omega, by omega, s', e8', z' e8', p', ph'⟩
    · have gr := (s.begun K1 K2 approaching (by decide) (by omega) e8 z t).grows s'.before d' e8'
      by_cases last : k + 1 = 231
      · obtain rfl : k = 230 := by omega
        exact .inr (out (.inl ⟨rfl, s', d', .inr gr⟩))
      · exact .inr (out (.inr (.inr (.inr ⟨by omega, s', d', gr⟩))))
  · exact .inr (out (.inr (.inl f)))
  · exact .inr (out (.inr (.inr (.inl f))))

/-! ## His place -/

/-- `k` runs that were not paused from the exit pipe: he still stands there, or, as long as he is in normal control, `Still`. -/
def Trail (k : Nat) (_ : Nat) (c : Plan.Core) : Prop := k = 0 ∧ Standing c ∨ 1 ≤ k ∧ (c.p.ram 0x0E = 8 → Stage Still (1031 + k) c)

private theorem goes {F : Nat → X → Nat → Prop} (R : Runner 3155 1262 F) {n : Nat} (hn : n < 1262) {c c' : Plan.Core} (s : Stage F n c) (e8 : c.p.ram 0x0E = 8)
    (t : Tick oneOne c 1 c') (e8' : c'.p.ram 0x0E = 8) : Stage F (n + 1) c' := by
  rcases ((s.next walk_checks near_checks R (by decide) hn (by rintro (e | e) <;> rw [e8] at e <;> cases e)).2 1 c' t).2 with ⟨_, s'⟩ | f | f
  · exact s'
  · have := f.engine; rw [e8'] at this; cases this
  · have := f.engine; rw [e8'] at this; cases this

theorem trail_counted : Counted Trail where
  start _ _ h _ := .inl ⟨rfl, h.standing⟩
  stay {k q c c'} hk x s e8 _ t h9 := by
    rcases x with ⟨rfl, x⟩ | ⟨h1, x⟩
    · rcases x.next t with ⟨_, x⟩ | ⟨h, _⟩
      · exact .inl ⟨rfl, x⟩
      · exact absurd h9 h
    · exact .inr ⟨h1, fun _ => (x e8).paused walk_checks near_checks still (by decide) (by omega) e8 t h9⟩
  next {k q c c'} hk x s e8 _ t h9 := by
    refine .inr ⟨by omega, fun e8' => ?_⟩
    rcases x with ⟨rfl, x⟩ | ⟨h1, x⟩
    · rcases x.next t with ⟨h, _⟩ | ⟨_, n⟩
      · exact (up_one h h9).elim
      · exact nudged_still (goes approaching (by decide) s e8 t e8') n
    · exact goes still (show 1031 + k < 1262 by omega) (x e8) e8 t e8'

theorem Trail.place {q : Nat} {c : Plan.Core} (h : Trail 231 q c) (e8 : c.p.ram 0x0E = 8) : pace c.p.ram < 807168 := by
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · cases h
  · exact still_place (h e8) e8

/-! ## At pixel 3155 -/

/-- He is below pixel 3153. -/
def Under3153 (_ : Nat) (c : Plan.Core) : Prop := pace c.p.ram < 807168

variable {b T : Nat} {X : Cls}

/-- `to_placed`, and he is below pixel 3153. -/
theorem to_trailed (C : Carried X) (hT : T ≤ 1910) :
    Leg oneOne T Risen1 fun q c => (Short1 q c ∧ Placed (fun q c => Under3153 q c ∧ X q c) q c) ∨ Aside b q c := by
  refine Leg.before ?_
  rintro q₀ c₀ ⟨lt, a, l₀, s, w, n, n1, n2, n3, n4⟩
  refine (approach_counted (trail_counted.and C.counted) (c₀.p.ram 0x762) T q₀ (9624 - left c₀.p.ram) n 19 (left c₀.p.ram + n) a (by omega) (by omega) (by omega)).mono
    (A' := fun q c => q₀ ≤ q ∧ Risen c ∧ c.p.ram 0x756 = 0 ∧ c.p.ram 0x762 = c₀.p.ram 0x762 ∧ left c₀.p.ram ≤ left c.p.ram ∧ Tied n 19 (left c₀.p.ram + n) q c.p.ram)
    (fun q c h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by have := h.2.2.2.2.1; omega, h.2.2.2.2.2⟩)
    (fun q c hq ⟨k, j, ⟨tr, xq⟩, h0, h1, h2, p, ph, x⟩ => ?_) q₀ c₀ ⟨Nat.le_refl _, s, w, rfl, Nat.le_refl _, n, Nat.le_refl _, n2, n3, Nat.le_refl _⟩
  have l := p.ticking.left
  have gr (n : Nat) (hn : n = 1031 + k) (s : Stage Approach n c) (dn : ¬ Down c.p.ram) (g : Grows 255 c.p.ram) : Aside b q c :=
    ⟨.grown, by simp, n, 9624 - left c₀.p.ram + j, by omega, by omega, by omega, by omega,
      s.stopped (by rcases g.engine with e | e <;> rw [e] <;> decide), dn, _, p⟩
  rcases x with ⟨e, s, dn, ⟨e8, z⟩ | g⟩ | f | f | ⟨_, s, dn, g⟩
  · obtain ⟨n', m1, m2, m3, m4⟩ := ph
    subst e
    exact .inl ⟨⟨by omega, s.near.1, s.near.2, p.pole, p.up, e8, s.timer e8, z, ⟨n', by omega, by omega, m3, by omega⟩, by omega⟩, s, tr.place e8, xq⟩
  · exact .inr (gr _ (by omega) s dn g)
  · exact .inr ⟨.dead, by simp, by show 163 ≤ q; omega, f.fallen p.up, .inr (by omega)⟩
  · exact .inr ⟨.sink, by simp, .inl ⟨by omega, by omega⟩, f.sinking p (by omega), p.ticking.timer⟩
  · exact .inr (gr _ rfl s dn g)

/-- **`placed_way` with the sharper place.** -/
theorem trailed_way (C : Carried X) (hT : T ≤ 1910) :
    Leg oneOne T (fun q c => q = 0 ∧ Boot.Start c) fun q c => (Short1 q c ∧ Placed (fun q c => Under3153 q c ∧ X q c) q c) ∨ Aside b q c :=
  onward (onward (onward (onward to_pipe1 to_room1) (to_side1 hT)) to_risen1) (to_trailed C hT)

/-- **`herded_way` with the sharper place.** -/
theorem herded_trailed (C : Carried X) : Leg oneOne 1910 (fun q c => q = 0 ∧ Boot.Start c)
    fun q c => (Short1 q c ∧ Placed (fun q c => Under3153 q c ∧ Herd400 q c ∧ X q c) q c) ∨ Aside b q c := by
  refine Leg.comp (B := fun q c => Short1 q c ∧ 1416 ≤ q) ((trailed_way (b := b) (herd_carried.and C) (Nat.le_refl _)).mono (fun _ _ h => h) fun q c _ h => ?_)
    (late_short.mono (fun _ _ h => h) fun _ _ _ h => .inr h)
  rcases h with ⟨s, p, u, h | h, x⟩ | h
  · exact .inr (.inl ⟨s, p, u, h, x⟩)
  · exact .inl ⟨s, h⟩
  · exact .inr (.inr h)

#print axioms trailed_way
#print axioms herded_trailed
end Smb.Level.Surface.Unit
