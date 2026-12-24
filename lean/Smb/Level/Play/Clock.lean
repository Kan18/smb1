import Smb.Level.Play.ClockRunFrame

/-!
# How fast the game timer runs

`left r` is what is left of the timer in frames: 24 for each unit of `count`, and the control timer `$787`. While the star flag's
task `$746` is 0 and `$0E` is not 5, a frame takes at most 1 off `left` and at most 1 off `count` (`Area.clock_runs`, for any area
that fits `clock`; `main_clock` for 1-1's main area). `Timer` and `$746` = 0 are kept from frame to frame. `Ticking L n` is what an
induction over `n` frames carries. The time-up flag stays 0 while the count is not 0 (`Area.clock_up`). Once `$746` is not 0 the star flag may turn the timer into points; nothing is said of that here.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- What is left on the timer, in frames. -/
def left (r : Ram) : Nat := 24 * count r + (r 0x787).toNat

/-- `Timed`, and the control timer is at most 24, where `RunGameTimer` sets it. -/
structure Timer (r : Ram) : Prop extends Timed r where
  clock : r 0x787 ≤ 0x18

/-! ## Following a number through the cuts -/

/-- Each joint takes the `i`th condition to the next. -/
def Stages (P : Nat → Ram → Prop) (m : Follow) : Nat → List ((Ram → Ram → Prop) × Follow) → Prop
  | _, [] => True
  | i, e :: es => e.2 = m ∧ (∀ a b, P i a → e.1 a b → P (i + 1) b) ∧ Stages P m (i + 1) es

theorem Trail.stages {P : Nat → Ram → Prop} {m : Follow} (hm : m.solo = false) (still : ∀ i a b, m.Still a b → P i a → P i b)
    (mono : ∀ i r, P i r → P (i + 1) r) : ∀ (es : List ((Ram → Ram → Prop) × Follow)) (i : Nat) {r r' : Ram},
      Stages P m i es → P i r → Trail m es r r' → P (i + es.length) r'
  | [], i, _, _, _, h, t => still i _ _ t h
  | e :: es, i, r, r', ⟨h1, h2, h3⟩, h, t => by
    rw [List.length_cons, show i + (es.length + 1) = i + 1 + es.length by omega]
    rcases t with t | ⟨a, b, s, k, t⟩
    · rw [hm] at t
      exact stages hm still mono es (i + 1) h3 (mono _ _ h) t
    · rw [h1] at t
      exact stages hm still mono es (i + 1) h3 (h2 _ _ (still _ _ _ s h) k) t

theorem count_eq {a b : Ram} (h : b 0x7F8 = a 0x7F8 ∧ b 0x7F9 = a 0x7F9 ∧ b 0x7FA = a 0x7FA) : count b = count a := by
  unfold count; rw [h.1, h.2.1, h.2.2]

theorem Lowered.count {a b : Ram} (h : Lowered a b) : count b = count a :=
  count_eq ⟨h.same _ (by decide) (by decide), h.same _ (by decide) (by decide), h.same _ (by decide) (by decide)⟩

theorem Lowered.left {a b : Ram} (h : Lowered a b) : left a ≤ left b + 1 := by
  unfold Play.left
  rw [h.count]
  rcases h.clock with e | ⟨h0, e⟩
  · rw [e]; omega
  · have : a 0x787 ≠ 0 → (a 0x787).toNat ≤ (a 0x787 - 1).toNat + 1 := by
      intro _
      have := (a 0x787).toNat_lt
      rw [UInt8.toNat_sub]
      simp only [UInt8.toNat_one]
      omega
    have := this h0
    rw [e]; omega

theorem Lowered.small {a b : Ram} (h : Lowered a b) (l : a 0x787 ≤ 0x18) : b 0x787 ≤ 0x18 := by
  rcases h.clock with e | ⟨h0, e⟩
  · rw [e]; exact l
  · rw [e]; generalize a 0x787 = u at *; bv_decide

/-- The digits are lowered just when `$787` is set again, so nothing is lost. -/
theorem reset_left {a m b : Ram} (h : Reset a m) (k : Less 0xF7 m b) : left b = left a ∧ count a = count b + 1 ∧ b 0x746 = a 0x746 ∧ b 0x787 = 0x18 ∧
    b 0x759 = a 0x759 := by
  obtain ⟨h0, h1, hs⟩ := h
  have c : count m = count a := count_eq ⟨hs _ (by decide) (by decide), hs _ (by decide) (by decide), hs _ (by decide) (by decide)⟩
  have e : b 0x787 = 0x18 := (k.same _ (by decide) (by decide)).trans h1
  have o := k.one
  refine ⟨?_, by omega, (k.same _ (by decide) (by decide)).trans (hs _ (by decide) (by decide)), e,
    (k.same _ (by decide) (by decide)).trans (hs _ (by decide) (by decide))⟩
  unfold left
  rw [e, h0, show (0x18 : UInt8).toNat = 24 from rfl, show (0 : UInt8).toNat = 0 from rfl]
  omega

/-! ## A frame -/

/-- A frame in which only `RunGameTimer` can lower the timer. The time-up flag stays 0 if the count was not 0. -/
theorem run_trail {r r' : Ram} (h0 : r 0x746 = 0) (hc : r 0x787 ≤ 0x18) (t : Trail running (effsOf runJoints) r r') :
    (r' 0x746 = 0 ∧ r' 0x787 ≤ 0x18 ∧ (r 0x759 = 0 → 1 ≤ count r → r' 0x759 = 0)) ∧ left r ≤ left r' + 1 ∧ count r ≤ count r' + 1 := by
  let P (i : Nat) (b : Ram) : Prop := (b 0x746 = 0 ∧ b 0x787 ≤ 0x18 ∧ (r 0x759 = 0 → 1 ≤ count r → b 0x759 = 0)) ∧
    left r ≤ left b + (if i = 0 then 0 else 1) ∧ count r ≤ count b + (if i < 6 then 0 else 1)
  have same {a b : Ram} (i : Nat) (h : b = a) (p : P i a) : P (i + 1) b := by
    subst h; obtain ⟨p1, p2, p3⟩ := p
    refine ⟨p1, ?_, ?_⟩
    · split at p2 <;> split <;> omega
    · split at p3 <;> split <;> omega
  refine Trail.stages (P := P) (m := running) rfl ?_ (fun i b p => same i rfl p) (effsOf runJoints) 0 ?_
    ⟨⟨h0, hc, fun h _ => h⟩, Nat.le_refl _, Nat.le_refl _⟩ t
  · rintro i a b ⟨s, _⟩ ⟨p1, p2, p3⟩
    have c : count b = count a := count_eq ⟨s _ (by decide), s _ (by decide), s _ (by decide)⟩
    have l : left b = left a := by unfold left; rw [c, s 0x787 (by decide)]
    exact ⟨⟨(s _ (by decide)).trans p1.1, by rw [s 0x787 (by decide)]; exact p1.2.1,
      fun x y => (s _ (by decide)).trans (p1.2.2 x y)⟩, by rw [l]; exact p2, by rw [c]; exact p3⟩
  · refine ⟨rfl, ?_, rfl, fun a b p e => same 1 e p, rfl, fun a b p e => same 2 e p, rfl, fun a b p e => same 3 e p, rfl, ?_, rfl, ?_,
      rfl, fun a b p e => same 6 e p, trivial⟩
    · intro a b p e
      have e : Lowered a b := e
      obtain ⟨p1, p2, p3⟩ := p
      have l := e.left
      have c := e.count
      have p2 : left r ≤ left a + 0 := p2
      have p3 : count r ≤ count a + 0 := p3
      refine ⟨⟨(e.same _ (by decide) (by decide)).trans p1.1, e.small p1.2.1,
        fun x y => (e.same _ (by decide) (by decide)).trans (p1.2.2 x y)⟩, ?_, ?_⟩
      · show left r ≤ left b + 1; omega
      · show count r ≤ count b + 0; omega
    · intro a b p e
      have e : TimeUp a b := e
      obtain ⟨z, s⟩ := e
      obtain ⟨p1, p2, p3⟩ := p
      have p2 : left r ≤ left a + 1 := p2
      have p3 : count r ≤ count a + 0 := p3
      have c : count b = count a := count_eq ⟨s _ (by decide) (by decide), s _ (by decide) (by decide), s _ (by decide) (by decide)⟩
      have l : left b = left a := by unfold left; rw [c, s 0x787 (by decide) (by decide)]
      refine ⟨⟨(s _ (by decide) (by decide)).trans p1.1, by rw [s 0x787 (by decide) (by decide)]; exact p1.2.1,
        fun _ y => absurd y (by omega)⟩, ?_, ?_⟩
      · show left r ≤ left b + 1; omega
      · show count r ≤ count b + 0; omega
    · rintro a b ⟨p1, p2, p3⟩ ⟨m, e, k⟩
      obtain ⟨l, c, f, g, u⟩ := reset_left e k
      have p2 : left r ≤ left a + 1 := p2
      have p3 : count r ≤ count a + 0 := p3
      refine ⟨⟨f.trans p1.1, by rw [g]; exact UInt8.le_refl _, fun x y => u.trans (p1.2.2 x y)⟩, ?_, ?_⟩
      · show left r ≤ left b + 1; omega
      · show count r ≤ count b + 1; omega

/-- The halfway page of the player who is not on stays. -/
theorem run_other {r r' : Ram} (t : Trail running (effsOf runJoints) r r') : r' 0x762 = r 0x762 := by
  refine Trail.stages (P := fun _ b => b 0x762 = r 0x762) (m := running) rfl (fun i a b s p => (s.1 _ (by decide)).trans p) (fun _ _ p => p)
    (effsOf runJoints) 0 ?_ rfl t
  have same {a b : Ram} (p : a 0x762 = r 0x762) (h : b = a) : b 0x762 = r 0x762 := h ▸ p
  refine ⟨rfl, ?_, rfl, fun a b p e => same p e, rfl, fun a b p e => same p e, rfl, fun a b p e => same p e, rfl, ?_, rfl, ?_,
    rfl, fun a b p e => same p e, trivial⟩
  · intro a b p e
    have e : Lowered a b := e
    exact (e.same _ (by decide) (by decide)).trans p
  · intro a b p e
    have e : TimeUp a b := e
    exact (e.2 _ (by decide) (by decide)).trans p
  · rintro a b p ⟨m, e, k⟩
    exact ((k.same _ (by decide) (by decide)).trans (e.2.2 _ (by decide) (by decide))).trans p

/-- Not one of the states after a death or a change of area. -/
theorem Area.Off.task_ne {A : Area} {r : Ram} (o : A.Off r) (h : r 0x772 = 3) : False := by
  rw [o.late.task] at h; cases h

theorem tick_of {S T : Spec} (h : S = T) {c c' : Plan.Core} {n : Nat} (t : Tick T c n c') : Tick S c n c' := by
  subst h; exact t

theorem Area.clock_entry {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) : Entry clock.Between c :=
  { he with ram := ⟨Area.clock_of hA he.ram.mem t, he.ram.two, he.ram.decimal⟩ }

theorem run_task {u : UInt8} (h : (gAt clock.G 0x0E).mem u = true) (h5 : u ≠ 5) : (VS.set [2, 3, 4, 6, 7, 8, 9, 0xA, 0xB, 0xC]).mem u = true := by
  have k : (allBytes.all fun u => !(gAt clock.G 0x0E).mem u || u == 5 || (VS.set [2, 3, 4, 6, 7, 8, 9, 0xA, 0xB, 0xC]).mem u) = true := by
    native_decide
  have := List.all_eq_true.1 k u (mem_allBytes u)
  simpa [h, h5] using this

/-- What the checked frames say of the state after one. -/
theorem Area.clock_trail {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timer c.p.ram)
    (h0 : c.p.ram 0x746 = 0) (h5 : c.p.ram 0x0E ≠ 5) {n : Nat} {c' : Plan.Core} (tick : Tick main.spec c n c')
    (play : c'.p.ram 0x772 = 3) : clock.Mem c'.p.ram ∧ Trail running (effsOf runJoints) c.p.ram c'.p.ram := by
  have e := Area.clock_entry hA he t.toTimed
  have e : Entry passing.Between c := { e with ram := ⟨passing_mem.2 e.ram.mem, e.ram.two, e.ram.decimal⟩ }
  have r := (Area.handler (js := runJoints) run_start run_frame (Area.routine passing_loader) e (fun d hd => by
    simp only [runStart, tasks, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h0]
    · exact run_task (e.ram.mem.glob 0x0E) h5) (Area.no_exit rfl c) (run_needs _)).2 n c' (tick_of passing_spec tick)
  rcases r.2.ram with ⟨b, tr⟩ | o
  · exact ⟨passing_mem.1 b.mem, tr⟩
  · exact (o.task_ne play).elim

/-- **A frame of play takes at most 1 off the timer**, counted in frames, while the star flag's task is 0 and `$0E` is not 5.
Such a frame cannot leave the level, so nothing has to be known about that. -/
theorem Area.clock_runs {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timer c.p.ram)
    (h0 : c.p.ram 0x746 = 0) (h5 : c.p.ram 0x0E ≠ 5) {n : Nat} {c' : Plan.Core} (tick : Tick main.spec c n c')
    (play : c'.p.ram 0x772 = 3) :
    Timer c'.p.ram ∧ c'.p.ram 0x746 = 0 ∧ count c.p.ram ≤ count c'.p.ram + 1 ∧
      24 * count c.p.ram + (c.p.ram 0x787).toNat ≤ 24 * count c'.p.ram + (c'.p.ram 0x787).toNat + 1 := by
  obtain ⟨m, tr⟩ := Area.clock_trail hA he t h0 h5 tick play
  obtain ⟨k1, k2, k3⟩ := run_trail h0 t.clock tr
  exact ⟨⟨clock_mem m, k1.2.1⟩, k1.1, k3, k2⟩

/-- **The time-up flag `$759` stays 0** in such a frame if there is something left on the timer when it starts. -/
theorem Area.clock_up {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timer c.p.ram)
    (h0 : c.p.ram 0x746 = 0) (h5 : c.p.ram 0x0E ≠ 5) (hc : 1 ≤ count c.p.ram) (hu : c.p.ram 0x759 = 0) {n : Nat} {c' : Plan.Core}
    (tick : Tick main.spec c n c') (play : c'.p.ram 0x772 = 3) : c'.p.ram 0x759 = 0 :=
  (run_trail h0 t.clock (Area.clock_trail hA he t h0 h5 tick play).2).1.2.2 hu hc

/-- `$762`, the halfway page of the player who is not on, does not change in play. -/
theorem Area.clock_other {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timer c.p.ram)
    (h0 : c.p.ram 0x746 = 0) (h5 : c.p.ram 0x0E ≠ 5) {n : Nat} {c' : Plan.Core}
    (tick : Tick main.spec c n c') (play : c'.p.ram 0x772 = 3) : c'.p.ram 0x762 = c.p.ram 0x762 :=
  run_other (Area.clock_trail hA he t h0 h5 tick play).2

/-- `n` frames after a state with `L` frames left on the timer. -/
structure Ticking (L n : Nat) (r : Ram) : Prop where
  timer : Timer r
  star : r 0x746 = 0
  left : L ≤ left r + n

theorem Area.clock_ticking {A : Area} (hA : A.fitsClock = true) {L q : Nat} {c : Plan.Core} (he : Entry A.Between c)
    (p : Ticking L q c.p.ram) (h5 : c.p.ram 0x0E ≠ 5) {n : Nat} {c' : Plan.Core} (tick : Tick main.spec c n c')
    (play : c'.p.ram 0x772 = 3) : Ticking L (q + 1) c'.p.ram := by
  obtain ⟨k1, k2, _, k4⟩ := Area.clock_runs hA he p.timer p.star h5 tick play
  have k4 : Play.left c.p.ram ≤ Play.left c'.p.ram + 1 := k4
  have := p.left
  exact ⟨k1, k2, by omega⟩

/-- What that says about the digits. -/
theorem Ticking.count {L n : Nat} {r : Ram} (p : Ticking L n r) : L ≤ 24 * count r + 24 + n := by
  have h := p.left
  have k : (r 0x787).toNat ≤ 24 := UInt8.le_iff_toNat_le.1 p.timer.clock
  unfold Play.left at h
  omega

/-- With 100 or more on the timer, the first digit is not 0. -/
theorem Decimal.hundreds_pos {r : Ram} (d : Decimal r) (h : 100 ≤ count r) : 1 ≤ r 0x7F8 ∧ r 0x7F8 ≤ 9 := by
  refine ⟨?_, d.hundreds⟩
  have h2 : (r 0x7F9).toNat ≤ 9 := UInt8.le_iff_toNat_le.1 d.tens
  have h3 : (r 0x7FA).toNat ≤ 9 := UInt8.le_iff_toNat_le.1 d.ones
  rw [UInt8.le_iff_toNat_le]
  show 1 ≤ (r 0x7F8).toNat
  unfold Play.count at h
  omega

/-- **The game timer in 1-1's main area.** One frame of play takes at most 1 off the count, and at most 1 off what is left in
frames, if the star flag's task is 0 and `$0E` is not 5. That the level is not left need not be known. -/
theorem main_clock {c : Plan.Core} (he : Entry main.Between c) (t : Timer c.p.ram) (h0 : c.p.ram 0x746 = 0) (h5 : c.p.ram 0x0E ≠ 5) :
    ∀ n c', Tick main.spec c n c' → Entry main.Between c' →
      Timer c'.p.ram ∧ c'.p.ram 0x746 = 0 ∧ count c.p.ram ≤ count c'.p.ram + 1 ∧
      24 * count c.p.ram + (c.p.ram 0x787).toNat ≤ 24 * count c'.p.ram + (c'.p.ram 0x787).toNat + 1 :=
  fun _ _ tick e' => Area.clock_runs main_fits he t h0 h5 tick e'.ram.mem.base.2.1

#print axioms main_clock
end Smb.Level.Play
