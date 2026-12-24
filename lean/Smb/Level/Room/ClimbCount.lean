import Smb.Bound.SweepRiseKeepAll
import Smb.Level.Room.Climb

/-!
# The game timer in the load and on the way up the exit pipe

`climb_count_as`: from `Exiting` to `Risen` the game timer loses exactly one unit. During the load and in the frame in which the entrance is set
up no digit changes (`digits_stay`). While he rises, `$787` is 0 at both ends of every frame but the last; a frame that took a unit would
leave 24 there. The last frame, in which `$0E` becomes 8, leaves 24, so it is the one that takes the unit.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Plan Smb.Hardware Smb.Abs Smb.Mach Smb.Sim Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Pipe Smb.Level.Surface

/-! ## Sets that a handler run keeps -/

theorem _root_.Smb.Bound.Sweep.Fits.having {K : Cells} {n : Node} {p : Plain} (h : Fits n p) (k : ∀ d ∈ K, d.2.mem (p.ram d.1) = true) :
    Fits (Smb.Bound.Sweep.having K n) p :=
  ⟨h.pc, h.sp, h.a, h.x, h.y, h.p, h.i, h.bad, h.cells, fun a => paint_mem (fun _ ht => k _ ht) fun _ => h.glob a, h.frame⟩

theorem kept_by {K : Cells} {m : Mark} {p : Plain} (h : keepsAll K m = true) (f : Fits (entry m.node.g) p) : ∀ d ∈ K, d.2.mem (p.ram d.1) = true :=
  fun d hd => VS.sub_sound (List.all_eq_true.1 h d hd) (f.glob d.1)

theorem stay_run {K : Cells} {r : Node} (ok : stayOk K r = true) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c) (fit : Fits r c.p)
    (k : ∀ d ∈ K, d.2.mem (c.p.ram d.1) = true) {n : Nat} {d : Plan.Core} (t : Tick pipeSpec c n d) : ∀ e ∈ K, e.2.mem (d.p.ram e.1) = true := by
  have fit := fit.having k
  unfold stayOk at ok
  simp only at ok
  split at ok
  · simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨ent, still⟩, chk⟩ := ok
    have run := in_pieces (R := fun m => keepsAll K m = true) (U := fun u => sweeps (keepsAll K) playing 60000 u = true)
      (fuel := 60000) (ord := playing) (fit.enter ent code al (fit.quiet still)) (fun d b => ?_) fun u hu => sweeps_check hu
    · obtain ⟨m, hm, _, _, fit', _⟩ := run.2 n d t
      exact kept_by hm fit'
    · refine (Reach.sweep chk (fun m h => ?_) b.here.code b.here.nmiOff (b.fits fit.glob)).bind ?_
      · simp only [Bool.and_eq_true] at h; exact h.1.1
      · rintro e ⟨code', off, m, _, h, f⟩
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨_, door⟩, next⟩ := h
        rw [rising_door] at door
        obtain ⟨size, h1, h2, h3, h4, h5⟩ := f.hears code' off door
        refine (hear rising_hear rfl rfl h1 h2 h3 h4 h5).mono fun x hx => ⟨hx.here.code, _, next, ?_⟩
        rw [rising_door]; exact hx.fits size f.glob
  · obtain ⟨chk, post⟩ := sweeps_check ok
    obtain ⟨δ, _, t, j, rfl, done, _, rfl, _⟩ := t
    obtain ⟨_, _, _, ret⟩ := handlerWith chk t code fit j done.1
    obtain ⟨m, b⟩ := ret done.2
    exact kept_by (post m b.mem) b.fit

theorem first_stays {K : Cells} (ok : firstStays K = true) (far : ∀ d ∈ K, d.1 < 0x800 ∧ d.1 ∉ frontCells ∧ d.1 ≠ 0x778) {c : Plan.Core} (h : Exiting c)
    (k : ∀ d ∈ K, d.2.mem (c.p.ram d.1) = true) {n : Nat} {d : Plan.Core} (t : Tick pipeSpec c n d) : ∀ e ∈ K, e.2.mem (d.p.ram e.1) = true := by
  obtain ⟨start, body⟩ := exit_begins h
  obtain ⟨chk, post⟩ := sweeps_check ok
  have run := in_pieces (R := fun m => keepsAll K m = true) (U := fun u => u = having K exiting) (fuel := 60000) (ord := tuned (melody silent) (stayOrd K))
    start (fun d b => ?_) fun u hu => by subst hu; exact ⟨chk, post⟩
  · obtain ⟨m, hm, _, _, fit, _⟩ := run.2 n d t
    exact kept_by hm fit
  exact (body d b).mono fun x ⟨code, fit, same⟩ => ⟨code, _, rfl, fit.having fun e he => by
    obtain ⟨f1, f2, f3⟩ := far e he
    rw [same _ f1 f2 f3]; exact k e he⟩

/-! ## The digits -/

theorem same_digit {u v : UInt8} (hu : u ≤ 9) (h : ∀ i, i < 5 → (digitSet i).mem u = true → (digitSet i).mem v = true) : v = u := by
  have k : (allBytes.all fun u => allBytes.all fun v => !decide (u ≤ 9) || !((List.range 5).all fun i => !(digitSet i).mem u || (digitSet i).mem v) || v == u) = true := by
    native_decide
  have := List.all_eq_true.1 (List.all_eq_true.1 k u (Smb.Abs.mem_allBytes u)) v (Smb.Abs.mem_allBytes v)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at this
  rcases this with (this | this) | this
  · exact absurd hu this
  · refine absurd this (by
      rw [Bool.not_eq_false, List.all_eq_true]
      intro i hi
      have := h i (List.mem_range.1 hi)
      cases e : (digitSet i).mem u
      · simp
      · simp [this e])
  · exact this

theorem digits_same {r r' : Ram} (d : Decimal r) (h : ∀ a ∈ ([0x7F8, 0x7F9, 0x7FA] : List UInt16), ∀ i, i < 5 →
    (digitSet i).mem (r a) = true → (digitSet i).mem (r' a) = true) : Play.count r' = Play.count r :=
  count_eq ⟨same_digit d.hundreds (h _ (by simp)), same_digit d.tens (h _ (by simp)), same_digit d.ones (h _ (by simp))⟩

/-- Whatever the mask, its digits are digits; `$787` is 0 in the entrance's; and what is known while he rises. -/
def ride : Area := { walk with G := paint (paint walk.G halfway) (bornCells ++ [(0x0E, .set [7])]) }

private theorem ride_clock : ride.fitsClock = true := by native_decide

private def decimalMask (n : Node) : Bool := [0x7F8, 0x7F9, 0x7FA].all fun a => (gAt n.g a).sub (below 10)
private def timedMask (n : Node) : Bool := areaMask n ride.G ride.rels ride.world ride.level && (addends.all fun a => (gAt n.g a).sub (.set [0])) &&
  (Play.slots.all fun a => (gAt n.g a).sub (.set [0])) && eqByte n.g 0x746 0 && eqByte n.g 0x0E 7 && eqByte n.g 0x772 3

private theorem exit_decimal : decimalMask (entry exitG) = true := by native_decide
private theorem rows_decimal : Rise.base.all (fun r => decimalMask r.2) = true := by native_decide
private theorem rows_still : Rise.base.all (fun r => !(gAt r.2.g 0x772).mem 3 || eqByte r.2.g 0x787 0) = true := by native_decide
private theorem rows_up : (Rise.base.filter goesUp).all (fun r => timedMask r.2) = true := by native_decide
private theorem rows_early : (Rise.base.filter fun r => !goesUp r).all (fun r => decide (3 ≤ r.1)) = true := by native_decide
private theorem rows_sized : ([0, 1] : List UInt8).all (fun v => ([0, 1, 2] : List UInt8).all fun w => Rise.base.all fun r => (sized v w r.2).sub r.2) = true := by
  native_decide

private theorem one_of {v u : UInt8} (h : (VS.set [v]).mem u = true) : u = v := by simpa [VS.mem] using h

private theorem decimal_of {n : Node} {c : Plan.Core} (ok : decimalMask n = true) (f : Fits n c.p) : Decimal c.p.ram := by
  have g {a : UInt16} (h : a ∈ ([0x7F8, 0x7F9, 0x7FA] : List UInt16)) : c.p.ram a ≤ 9 :=
    UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (below_lt (n := 10) (VS.sub_sound (List.all_eq_true.1 ok a h) (f.glob a)) (by decide)))
  exact ⟨g (by simp), g (by simp), g (by simp)⟩

/-! ## A frame in which he rises -/

/-- In a frame of play the timer does not go up. -/
theorem left_le {r r' : Ram} (t : Trail running (effsOf runJoints) r r') : left r' ≤ left r := by
  refine Trail.stages (P := fun _ b => left b ≤ left r) (m := running) rfl (fun i a b s p => ?_) (fun _ _ p => p) (effsOf runJoints) 0 ?_ (Nat.le_refl _) t
  · have c : Play.count b = Play.count a := count_eq ⟨s.1 _ (by decide), s.1 _ (by decide), s.1 _ (by decide)⟩
    have l : left b = left a := by unfold left; rw [c, s.1 0x787 (by decide)]
    rw [l]; exact p
  have same {a b : Ram} (p : left a ≤ left r) (h : b = a) : left b ≤ left r := h ▸ p
  refine ⟨rfl, ?_, rfl, fun a b p e => same p e, rfl, fun a b p e => same p e, rfl, fun a b p e => same p e, rfl, ?_, rfl, ?_,
    rfl, fun a b p e => same p e, trivial⟩
  · intro a b p e
    have e : Lowered a b := e
    have p : left a ≤ left r := p
    show left b ≤ left r
    refine Nat.le_trans ?_ p
    unfold left
    rw [e.count]
    rcases e.clock with e | ⟨h0, e⟩
    · rw [e]; exact Nat.le_refl _
    · have : (a 0x787 - 1).toNat ≤ (a 0x787).toNat := by
        refine UInt8.le_iff_toNat_le.1 ?_
        revert h0; generalize a 0x787 = u; intro h0; bv_decide
      rw [e]; omega
  · intro a b p e
    obtain ⟨_, s⟩ : TimeUp a b := e
    have p : left a ≤ left r := p
    have c : Play.count b = Play.count a := count_eq ⟨s _ (by decide) (by decide), s _ (by decide) (by decide), s _ (by decide) (by decide)⟩
    show left b ≤ left r
    unfold left at p ⊢
    rw [c, s 0x787 (by decide) (by decide)]; exact p
  · rintro a b p ⟨m, e, k⟩
    have p : left a ≤ left r := p
    show left b ≤ left r
    rw [(reset_left e k).1]; exact p

theorem up_tick {r : Ranked} (hr : r ∈ Rise.base.filter goesUp) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c) (fit : Fits r.2 c.p) {n : Nat}
    {d : Plan.Core} (t : Tick pipeSpec c n d) : left d.p.ram ≤ left c.p.ram ∧ left c.p.ram ≤ left d.p.ram + 1 ∧ d.p.ram 0x772 = 3 := by
  have ok := List.all_eq_true.1 rows_up r hr
  simp only [timedMask, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨ar, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩ := ok
  have e7 : c.p.ram 0x0E = 7 := fit.byte t4
  have z : c.p.ram 0x787 = 0 := by
    have k := List.all_eq_true.1 rows_still r (List.mem_filter.1 hr).1
    have m := fit.glob 0x772
    rw [fit.byte t5] at m
    have m : (gAt r.2.g 0x772).mem 3 = true := m
    rw [m] at k
    exact fit.byte (by simpa using k)
  have timer : Timer c.p.ram := by
    refine ⟨⟨decimal_of (List.all_eq_true.1 rows_decimal r (List.mem_filter.1 hr).1) fit, fun a ha => one_of (VS.sub_sound (t1 a ha) (fit.glob a)),
      fun a ha => ?_, by rw [e7]; decide⟩, by rw [z]; decide⟩
    rw [one_of (VS.sub_sound (t2 a ha) (fit.glob a))]; decide
  have play : d.p.ram 0x772 = 3 := one_of (stay_run (Rise.play_stays r hr) code al fit (fun e he => by
    rw [List.mem_singleton.1 he]; show (VS.set [3]).mem (c.p.ram 0x772) = true
    rw [fit.byte t5]; rfl) t (0x772, .set [3]) (List.mem_singleton.2 rfl))
  have en : Entry ride.Between c := fit.entry code al ar
  have t' : Tick main.spec c n d := t
  have star : c.p.ram 0x746 = 0 := fit.byte t3
  have five : c.p.ram 0x0E ≠ 5 := by rw [e7]; decide
  exact ⟨left_le (Area.clock_trail ride_clock en timer star five t' play).2, (Area.clock_runs ride_clock en timer star five t' play).2.2.2, play⟩

/-! ## The leg -/

private theorem row_of {v w : UInt8} (hv : v < 2) (hw : w < 3) {r : Ranked} (hr : r ∈ sizedRows v w Rise.base) :
    ∃ s ∈ Rise.base, s.1 = r.1 ∧ r.2.sub s.2 = true := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
  have a : v ∈ ([0, 1] : List UInt8) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; revert hv; bv_decide
  have b : w ∈ ([0, 1, 2] : List UInt8) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; revert hw; bv_decide
  exact ⟨s, hs, rfl, List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 rows_sized v a) w b) s hs⟩

private theorem far_digit {a : UInt16} (ha : a ∈ ([0x7F8, 0x7F9, 0x7FA] : List UInt16)) (i : Nat) :
    ∀ d ∈ ([(a, digitSet i)] : Cells), d.1 < 0x800 ∧ d.1 ∉ frontCells ∧ d.1 ≠ 0x778 := by
  intro d hd
  rw [List.mem_singleton.1 hd]
  show a < 0x800 ∧ a ∉ frontCells ∧ a ≠ 0x778
  clear hd; revert a; decide

theorem first_count {c : Plan.Core} (h : Exiting c) {n : Nat} {d : Plan.Core} (t : Tick pipeSpec c n d) : Play.count d.p.ram = Play.count c.p.ram :=
  digits_same (decimal_of exit_decimal h.fits) fun a ha i hi m =>
    first_stays (Bool.and_eq_true_iff.1 (Rise.digits_stay ha hi)).1 (far_digit ha i) h (fun e he => by rw [List.mem_singleton.1 he]; exact m) t
      (a, digitSet i) (List.mem_singleton.2 rfl)

/-- **The one unit.** A run from a mask changes the count only if it ends in control, and then takes one unit. -/
theorem row_count {v w : UInt8} (hv : v < 2) (hw : w < 3) {r : Ranked} (hr : r ∈ sizedRows v w Rise.base) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c)
    (fit : Fits r.2 c.p) {n : Nat} {d : Plan.Core} (t : Tick pipeSpec c n d) :
    (∀ b, On (sizedRows v w Rise.base) b d → Play.count d.p.ram = Play.count c.p.ram) ∧ (r.1 ≤ n → Risen d → Play.count d.p.ram + 1 = Play.count c.p.ram) := by
  obtain ⟨s, hs, rank, sub⟩ := row_of hv hw hr
  have fit := fit.mono sub
  cases up : goesUp s
  · have hf : s ∈ Rise.base.filter fun r => !goesUp r := List.mem_filter.2 ⟨hs, by rw [up]; rfl⟩
    have e : Play.count d.p.ram = Play.count c.p.ram :=
      digits_same (decimal_of (List.all_eq_true.1 rows_decimal s hs) fit) fun a ha i hi m =>
        stay_run (List.all_eq_true.1 (Bool.and_eq_true_iff.1 (Rise.digits_stay ha hi)).2 s hf) code al fit
          (fun e he => by rw [List.mem_singleton.1 he]; exact m) t (a, digitSet i) (List.mem_singleton.2 rfl)
    refine ⟨fun _ _ => e, fun le _ => ?_⟩
    have three := of_decide_eq_true (List.all_eq_true.1 rows_early s hf)
    have two : n = 1 ∨ n = 2 := by
      obtain ⟨_, _, _, _, _, _, _, _, x⟩ := t
      rcases x with x | x
      · exact .inl x.1
      · exact .inr x.1
    omega
  · have hf : s ∈ Rise.base.filter goesUp := List.mem_filter.2 ⟨hs, up⟩
    obtain ⟨l1, l2, play⟩ := up_tick hf code al fit t
    have z : c.p.ram 0x787 = 0 := by
      have k := List.all_eq_true.1 rows_still s hs
      have ok := List.all_eq_true.1 rows_up s hf
      simp only [timedMask, Bool.and_eq_true] at ok
      have m := fit.glob 0x772
      rw [fit.byte ok.2] at m
      have m : (gAt s.2.g 0x772).mem 3 = true := m
      rw [m] at k
      exact fit.byte (by simpa using k)
    have z0 : (c.p.ram 0x787).toNat = 0 := by rw [z]; rfl
    unfold left at l1 l2
    refine ⟨fun b ⟨_, _, r', hr', _, f'⟩ => ?_, fun _ e => ?_⟩
    · obtain ⟨s', hs', _, sub'⟩ := row_of hv hw hr'
      have f' := f'.mono sub'
      have k := List.all_eq_true.1 rows_still s' hs'
      have m := f'.glob 0x772
      rw [play] at m
      have m : (gAt s'.2.g 0x772).mem 3 = true := m
      rw [m] at k
      have y : (d.p.ram 0x787).toNat = 0 := by rw [f'.byte (a := 0x787) (v := 0) (by simpa using k)]; rfl
      omega
    · have y : (d.p.ram 0x787).toNat = 24 := by rw [e.timer.2.2]; rfl
      omega

theorem climb_count_pipe {v w : UInt8} (hv : v < 2) (hw : w < 3) (T start k : Nat) :
    Leg pipeSpec T (fun q c => start ≤ q ∧ Exiting c ∧ Sized v w c ∧ Play.count c.p.ram = k)
      fun q c => start + 122 ≤ q ∧ Risen c ∧ Sized v w c ∧ Play.count c.p.ram + 1 = k := by
  refine Leg.comp (B := fun q c => On (sizedRows v w Rise.base) (start + 122 - q) c ∧ Play.count c.p.ram = k) ?_ ?_
  · refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (first_exit h.2.1 h.2.2.1).1) fun q c n d _ h t _ => .inr ?_
    have same := first_count h.2.1 t
    have short : n ≤ 2 := by
      obtain ⟨_, _, _, _, _, _, _, _, x⟩ := t
      rcases x with x | x <;> omega
    rcases (first_exit h.2.1 h.2.2.1).2 n d t with ⟨a, _⟩ | ⟨a, b, r, hr, le, f⟩
    · omega
    · exact .inl ⟨⟨a, b, r, hr, by omega, f⟩, same.trans h.2.2.2⟩
  · refine Leg.of_inv _ (fun _ _ h => h) (fun q c _ h => ?_) fun q c n d _ h t _ => ?_
    · obtain ⟨⟨code, al, r, hr, _, fit⟩, _⟩ := h
      exact (rise_run (List.all_eq_true.1 (Rise.valid hv hw).2 r hr) code al fit).1
    · obtain ⟨⟨code, al, r, hr, le, fit⟩, u⟩ := h
      obtain ⟨c1, c2⟩ := row_count hv hw hr code al fit t
      rcases (rise_run (List.all_eq_true.1 (Rise.valid hv hw).2 r hr) code al fit).2 n d t with ⟨x, y⟩ | ⟨x, y, r', hr', le', z⟩
      · obtain ⟨y1, y2⟩ := arrived_risen hv hw y
        exact .inr ⟨by omega, y1, y2, (c2 x y1).trans u⟩
      · have on : On (sizedRows v w Rise.base) (start + 122 - (q + n)) d := ⟨x, y, r', hr', by omega, z⟩
        exact .inl ⟨on, (c1 _ on).trans u⟩

/-- **The load and the way up, with the game timer's count**: exactly one unit is lost. -/
theorem climb_count_as {v w : UInt8} (hv : v < 2) (hw : w < 3) (T start k : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Exiting c ∧ Sized v w c ∧ Play.count c.p.ram = k)
      fun q c => start + 122 ≤ q ∧ Risen c ∧ Sized v w c ∧ Play.count c.p.ram + 1 = k :=
  leg_level (climb_count_pipe hv hw T start k)

#print axioms climb_count_as
end Smb.Level.Room
