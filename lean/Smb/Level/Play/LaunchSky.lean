import Smb.Level.Play.LaunchModes
import Smb.Level.Play.LaunchFlat
import Smb.Level.Play.LaunchUp
import Smb.Exec.Play.GameTimer

/-!
# One frame of the launch, for his cells and the clock

`Sky i a r` is what is known at the end of frame `i` of the launch, `a` frames of air being certain. `Sky.move` is his
routine, `Sky.down` the collision behind it, and `Sky.stay` a frame in which the game is paused.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Stride Smb.Level.Fall Smb.Exec.Launch
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (X readX stopped forward source raw stepX)
open Smb.Model.Play

/-! ## The clock -/

def time (r : Ram) : Nat := 100 * (r 0x7F8).toNat + 10 * (r 0x7F9).toNat + (r 0x7FA).toNat

/-- The clock shows at least 400 less one for each frame, and no digit is being changed. -/
structure Clock (i : Nat) (r : Ram) : Prop where
  idle : r 0x137 = 0 ∧ r 0x138 = 0
  digit : (r 0x7F8).toNat ≤ 9 ∧ (r 0x7F9).toNat ≤ 9 ∧ (r 0x7FA).toNat ≤ 9
  least : 400 ≤ time r + i
  most : time r < 500

/-- What `RunGameTimer` may do. -/
structure Ticks (r r' : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges timerRanges a = false → r' a = r a
  idle : r' 0x137 = 0 ∧ r' 0x138 = 0
  digit : (r' 0x7F8 = r 0x7F8 ∧ r' 0x7F9 = r 0x7F9 ∧ r' 0x7FA = r 0x7FA) ∨
    (r' 0x7F8, r' 0x7F9, r' 0x7FA) = clockTick (r 0x7F8) (r 0x7F9) (r 0x7FA)

theorem tick_ok : (List.range 10).all (fun a => (List.range 10).all fun b => (List.range 10).all fun c =>
    let t := clockTick a.toUInt8 b.toUInt8 c.toUInt8
    100 * a + 10 * b + c == 0 ||
      (decide (t.1.toNat ≤ 9) && decide (t.2.1.toNat ≤ 9) && decide (t.2.2.toNat ≤ 9) &&
        100 * t.1.toNat + 10 * t.2.1.toNat + t.2.2.toNat + 1 == 100 * a + 10 * b + c)) = true := by native_decide

theorem Clock.congr {i : Nat} {r r' : Ram} (c : Clock i r) (h : ∀ a ∈ digits, r' a = r a) : Clock i r' := by
  have e : time r' = time r := by unfold time; rw [h 0x7F8 (by decide), h 0x7F9 (by decide), h 0x7FA (by decide)]
  exact ⟨by rw [h 0x137 (by decide), h 0x138 (by decide)]; exact c.idle,
    by rw [h 0x7F8 (by decide), h 0x7F9 (by decide), h 0x7FA (by decide)]; exact c.digit, by rw [e]; exact c.least, by rw [e]; exact c.most⟩

theorem Clock.later {i : Nat} {r : Ram} (c : Clock i r) : Clock (i + 1) r := ⟨c.idle, c.digit, by have := c.least; omega, c.most⟩

theorem Clock.tick {i : Nat} {r r' : Ram} (c : Clock i r) (hi : i < 400) (t : Ticks r r') : Clock (i + 1) r' := by
  obtain ⟨d1, d2, d3⟩ := c.digit
  have l := c.least; have m := c.most
  rcases t.digit with ⟨e1, e2, e3⟩ | e
  · have e : time r' = time r := by unfold time; rw [e1, e2, e3]
    exact ⟨t.idle, by rw [e1, e2, e3]; exact ⟨d1, d2, d3⟩, by omega, by omega⟩
  · have k := tick_ok
    simp only [List.all_eq_true, List.mem_range] at k
    have k := k (r 0x7F8).toNat (by omega) (r 0x7F9).toNat (by omega) (r 0x7FA).toNat (by omega)
    rw [show (r 0x7F8).toNat.toUInt8 = _ from UInt8.ofNat_toNat, show (r 0x7F9).toNat.toUInt8 = _ from UInt8.ofNat_toNat,
      show (r 0x7FA).toNat.toUInt8 = _ from UInt8.ofNat_toNat, ← e] at k
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at k
    have l' := l; have m' := m
    unfold time at l' m'
    rcases k with k | ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩
    · omega
    · exact ⟨t.idle, ⟨k1, k2, k3⟩, by unfold time; omega, by unfold time; omega⟩

theorem Clock.high {i : Nat} {r : Ram} (c : Clock i r) (hi : i ≤ 100) : r 0x7F8 = 3 ∨ r 0x7F8 = 4 := by
  have l := c.least; have m := c.most; obtain ⟨d1, d2, d3⟩ := c.digit
  unfold time at l m
  have : (r 0x7F8).toNat = 3 ∨ (r 0x7F8).toNat = 4 := by omega
  exact this.imp (fun h => UInt8.toNat.inj h) fun h => UInt8.toNat.inj h

/-! ## His cells -/

/-- The end of frame `i` of the launch. -/
structure Sky (i a : Nat) (r : Ram) : Prop where
  engine : r 0x0E = 8
  steer : Steer r
  run : Launch (40 * 256) i (posn r) (readX r) a
  left : Left i (posn r) (readX r)
  up : Up a r
  clock : Clock i r

/-- What the area says about the state at his routine. -/
structure OpenAt (r : Ram) : Prop where
  flat : flat (hc r) = true
  small : r 0x754 ≠ 0
  sides : r 0x490 &&& 3 = 3
  dry : r 0x74E ≠ 0

/-- Behind his routine: he may also be at the ground's height, still in the air. -/
def Spot (a : Nat) (b : Ram) : Prop :=
  (a = 0 ∧ b 0x1D = 0 ∧ b 0xCE = 0xB0 ∧ b 0x9F = 0 ∧ b 0x433 = 0) ∨ (1 ≤ a ∧ a ≤ 20 ∧ b 0x1D = 1 ∧ airOf b ∈ flights a) ∨
    (a = 0 ∧ b 0x1D = 1 ∧ 0xB0 ≤ b 0xCE ∧ b 0xCE < 0xB5 ∧ b 0x9F < 6)

/-- Behind his routine in frame `i`, which started from `x`. -/
structure Moved (i a : Nat) (x b : Ram) : Prop where
  run : Launch (40 * 256) (i + 1) (posn b) (readX b) a
  left : Left (i + 1) (posn b) (readX b)
  flat : flat (hc b) = true
  near : posn b < 20480
  page : b 0xB5 = 1
  spot : Spot a b
  count : b 0x73D = x 0x73D ∧ b 0x73F = x 0x73F
  duck : b 0x714 = 0
  rel : b 0x3AD = b 0x86

theorem one_way (v : UInt8) : rightOf v = 0 ∨ leftOf v = 0 := by unfold rightOf leftOf; split <;> split <;> omega

theorem still0 {r x : Ram} (h : launch0.Still r x) (a : UInt16) (ha : a ∈ launch0.held) : x a = r a := h.1 a ha

theorem readX_congr {r x : Ram} (h : ∀ a ∈ ([0x57, 0x705, 0x33, 0x45, 0x700, 0x703] : List UInt16), x a = r a) : readX x = readX r := by
  unfold readX
  rw [h 0x57 (by decide), h 0x705 (by decide), h 0x33 (by decide), h 0x45 (by decide), h 0x700 (by decide), h 0x703 (by decide)]

theorem posn_congr {r x : Ram} (h : ∀ a ∈ ([0x86, 0x400] : List UInt16), x a = r a) : posn x = posn r := by
  unfold posn; rw [h 0x86 (by decide), h 0x400 (by decide)]

theorem Up.congr {a : Nat} {r x : Ram} (u : Up a r) (h : ∀ i ∈ upright, x i = r i) : Up a x := by
  have e : airOf x = airOf r := airOf_congr fun i hi => h i (by revert i; decide)
  refine ⟨(h _ (by decide)).trans u.page, ?_⟩
  rw [h 0x1D (by decide), h 0xCE (by decide), h 0x9F (by decide), h 0x433 (by decide), e]
  exact u.spot

theorem coast0 {r x : Ram} (h : launch0.Still r x) : Coast r x :=
  ⟨fun i hi => h.1 i (by revert i; decide), .inl (h.1 _ (by decide)), fun c hc => .inl (h.1 _ (by
    have : ∀ c ∈ colliding.loose.map (·.1), c ∈ launch0.held := by decide
    exact this _ (List.mem_map.2 ⟨c, hc, rfl⟩)))⟩

/-- Nothing has happened to him. -/
theorem Sky.keep {i a : Nat} {r x : Ram} (s : Sky i a r) (h : launch0.Still r x) : Sky i a x := by
  have k := h.1
  refine ⟨(k _ (by decide)).trans s.engine, (coast0 h).steer s.steer, ?_, ?_, s.up.congr fun i hi => k i (by revert i; decide),
    s.clock.congr fun i hi => k i (by revert i; decide)⟩
  · rw [readX_congr fun i hi => k i (by revert i; decide), posn_congr fun i hi => k i (by revert i; decide)]; exact s.run
  · rw [readX_congr fun i hi => k i (by revert i; decide), posn_congr fun i hi => k i (by revert i; decide)]; exact s.left

/-- A frame without his routine. -/
theorem Sky.stay {i a : Nat} {r : Ram} (s : Sky i a r) (hi : i < Smb.Exec.Launch.frames) : Sky (i + 1) a r :=
  ⟨s.engine, s.steer, s.run.move hi (idle_succ (.inl rfl)) s.run.1 (by omega) (by omega),
    s.left.move hi List.mem_cons_self (by omega) s.steer.speed, s.up, s.clock.later⟩

/-- **His routine.** -/
theorem Sky.move {i a : Nat} {x b : Ram} (s : Sky i a x) (hi : i < Smb.Exec.Launch.frames) (o : OpenAt x) (st : Stepped x b) :
    ∃ a', Moved i a' x b := by
  have ag := st.agree (steady st.dry s.steer)
  have g {i : UInt16} (hi : Mcell i = true) : b i = moveRam x i := ag i hi
  have h8 := s.engine
  -- his height
  obtain ⟨pg, up⟩ := up_move st.dry h8 s.up
  have ea : airOf b = airOf (moveRam x) := airOf_congr fun i hi => g (by revert i; decide)
  obtain ⟨a', nx, sp⟩ : ∃ a', airNext a (source x 0x1D) a' ∧ Spot a' b := by
    unfold Spot
    rw [g (i := 0x1D) (by decide), g (i := 0xCE) (by decide), g (i := 0x9F) (by decide), g (i := 0x433) (by decide), ea]
    rcases up with ⟨h1, h2, h3⟩ | ⟨a', h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨0, by unfold airNext; rw [ite_eq_left h1, ite_eq_left h2], .inl ⟨rfl, h3⟩⟩
    · exact ⟨a', h1, .inr (.inl h2)⟩
    · exact ⟨0, by unfold airNext airAfter; rw [ite_eq_right (by omega), ite_eq_left h1]; simp, .inr (.inr ⟨rfl, h3⟩)⟩
  -- his speed
  obtain ⟨c490, c74E, c0E, c783, c0A, c0C, cg, cair⟩ := source_cells x h8
  have step := Smb.Bound.Opening33.read_raw (source x)
  rw [Stride.source_x] at step
  rw [c490, c74E, c0E, c783, h8] at step
  have sy : speed x = (readX (raw (source x))).v := rfl
  have ok : speedOk (speed x) = true := speed_ok s.steer.speed
  have x1D : a ≠ 0 → x 0x1D ≠ 0 := fun h => by
    rcases s.up.spot with h1 | h1
    · exact absurd h1.1 h
    · rw [h1.2.2.1]; decide
  have hs := routine_succ (x := readX x) o.sides o.dry (fun h0 => ⟨(cg h0).2, c0A⟩) (fun _ => c0C)
    (fun h => cair (x1D h)) nx step (.inl rfl)
  have lg := left_ground (x := readX x) o.sides o.dry (fun h0 => ⟨(cg h0).2, c0A⟩) (fun _ => c0C) step
  have dir := (Smb.Bound.Opening33.stopped_ok (readX (raw (source x))) (speed x) (.inl rfl)).1
  rw [← sy] at hs lg
  have a40 := allowL_le ok
  have r40 := rightOf_le (speed x)
  have one := one_way (speed x)
  have L := s.left.move (p' := posn x + rightOf (speed x) - leftOf (speed x)) (x' := stopped (readX (raw (source x))) (speed x)) hi
    (List.mem_cons_of_mem _ lg) (show _ ≤ _ + leftOf (speed x) by omega) ok
  have R := s.run.move (p' := posn x + rightOf (speed x) - leftOf (speed x)) (x' := stopped (readX (raw (source x))) (speed x)) hi hs dir
    (by omega) (by omega)
  have l1 := L.room
  have l2 := R.short hi
  -- so the screen stays, and he is at no edge
  obtain ⟨e57, fl, ps⟩ := flat_move st.dry s.steer.speed o.flat (by omega) (by omega) (by omega)
  have p755 : x 0x755 < 0x50 := by
    have := o.flat
    simp only [Smb.Level.Play.flat, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  obtain ⟨c1, c2, c3, c4⟩ := flat_screen st.dry p755 o.small
  have hb : hc b = hc (moveRam x) := by
    simp only [hc, g (i := 0x6D) (by decide), g (i := 0x86) (by decide), g (i := 0x400) (by decide), g (i := 0x71A) (by decide),
      g (i := 0x71C) (by decide), g (i := 0x71B) (by decide), g (i := 0x71D) (by decide), g (i := 0x3A1) (by decide), g (i := 0x57) (by decide),
      g (i := 0x6FF) (by decide), g (i := 0x755) (by decide), g (i := 0x785) (by decide), g (i := 0x09) (by decide)]
  have pb : posn b = posn x + rightOf (speed x) - leftOf (speed x) := (posn_congr fun i hi => g (by revert i; decide)).trans ps
  have xb : readX b = stopped (readX (raw (source x))) (speed x) := by
    rw [readX_congr (r := moveRam x) fun i hi => g (by revert i; decide), x_move, e57]
  refine ⟨a', by rw [pb, xb]; exact R, by rw [pb, xb]; exact L, by rw [hb]; exact fl, by omega, (g (by decide)).trans pg, sp,
    ⟨(g (by decide)).trans c1, (g (by decide)).trans c2⟩, (g (by decide)).trans c3, ?_⟩
  have l0 : moveRam x 0x71C = 0 := by
    simp only [Smb.Level.Play.flat, Bool.and_eq_true, beq_iff_eq] at fl
    exact fl.1.1.1.1.2
  rw [g (i := 0x3AD) (by decide), g (i := 0x86) (by decide), c4, l0]
  exact UInt8.sub_zero _

/-! ## Behind his routine -/

def Launched (x b : Ram) : Prop := OpenAt x ∧ Stepped x b
/-- He lands from no higher than the ground. -/
def Lands (r r' : Ram) : Prop := r' = r ∧ 0xB0 ≤ r 0xCE

def launchEffs1 : List (Kind × (Ram → Ram → Prop) × Follow) := [(.gate, Launched, launch1), (.opt, Lands, launch2)]
def launchEffs2 : List (Kind × (Ram → Ram → Prop) × Follow) := [(.must, Ticks, launch3)]

/-- The cells that the collision leaves alone, whether he lands or not. -/
def calm : List UInt16 := launch2.held

/-- The box says that the cell has a value of `v`. -/
def gives (y : Box) (a : UInt16) (v : VS) : Bool := y.cells.any fun d => d.1 == a && d.2.sub v

theorem gives_mem {y : Box} {s : Ram} (k : ∀ d ∈ y.cells, d.2.mem (s d.1) = true) {a : UInt16} {v : VS} (h : gives y a v = true) :
    v.mem (s a) = true := by
  obtain ⟨d, hd, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1]; exact VS.sub_sound h.2 (k d hd)

theorem last_cells {s : Ram} (k : Knows launchLast.2 s) : s 0x0E = 8 ∧
    (s 0x1D = 1 ∧ s 0xCE < 0xB0 ∨ s 0x1D = 0 ∧ s 0xCE = 0xB0 ∧ s 0x9F = 0 ∧ s 0x433 = 0) := by
  obtain ⟨y, hy, k⟩ := k
  simp only [launchLast, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
  have one {a : UInt16} {u : UInt8} (h : gives y a (.set [u]) = true) : s a = u := by simpa [VS.mem] using gives_mem k h
  rcases hy with rfl | rfl
  · refine ⟨one (by native_decide), .inl ⟨one (by native_decide), ?_⟩⟩
    have h := gives_mem k (a := 0xCE) (v := span 0x15 0xAF) (by native_decide)
    have all : ∀ n : Nat, n < 256 → (span 0x15 0xAF).mem n.toUInt8 = true → n.toUInt8 < 0xB0 := by native_decide
    have := all (s 0xCE).toNat (s 0xCE).toNat_lt
    rw [show (s 0xCE).toNat.toUInt8 = _ from UInt8.ofNat_toNat] at this
    exact this h
  · exact ⟨one (by native_decide), .inr ⟨one (by native_decide), one (by native_decide), one (by native_decide), one (by native_decide)⟩⟩

theorem cat_low {c d : UInt8} (h : cat c d < 0xB000) : c < 0xB0 := by unfold cat at h; bv_decide

/-- **The collision**: he is in the air or on the ground, as the certain frames of air say. -/
theorem Moved.down {i a : Nat} {x b s : Ram} (m : Moved i a x b) (k : Knows launchLast.2 s)
    (t : Trip false true launch1 [(.opt, Lands, launch2)] b s) : (∀ c ∈ calm, s c = b c) ∧ Up a s := by
  obtain ⟨_, la⟩ := last_cells k
  have ce : s 0xCE = b 0xCE ∨ 0xB0 ≤ b 0xCE ∧ s 0xCE = 0xB0 := by
    rcases t with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, p, h1, ⟨rfl, h2⟩, _, h3⟩
    · exact .inl (h.1 _ (by decide))
    · cases h
    · have e : p 0xCE = b 0xCE := h1.1 _ (by decide)
      rw [e] at h2
      rcases h3.2 (0xCE, .set [0xB0]) List.mem_cons_self with h | h
      · exact .inl (h.trans e)
      · exact .inr ⟨h2, by simpa [VS.mem] using h⟩
  have own : ∀ c ∈ calm, s c = b c := fun c hc => by
    rcases t with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, p, h1, ⟨rfl, h2⟩, _, h3⟩
    · exact h.1 _ (by revert c; decide)
    · cases h
    · exact (h3.1 _ hc).trans (h1.1 _ (by revert c; decide))
  have air (h : b 0xCE < 0xB0) : airOf s = airOf b := by
    rcases t with ⟨_, _, h'⟩ | ⟨h, _⟩ | ⟨_, p, h1, ⟨rfl, h2⟩, _, h3⟩
    · exact airOf_congr fun i hi => h'.1 i (by revert i; decide)
    · cases h
    · rw [h1.1 _ (by decide)] at h2; exact absurd h (UInt8.not_lt.2 h2)
  refine ⟨own, (own _ (by decide)).trans m.page, ?_⟩
  rcases m.spot with ⟨h0, _, h2, _⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h0, _, h2, _⟩
  · refine .inl ⟨h0, ?_⟩
    refine la.resolve_left fun h => ?_
    rcases ce with e | e
    · rw [e, h2] at h; exact absurd h.2 (by decide)
    · rw [e.2] at h; exact absurd h.2 (by decide)
  · have low : b 0xCE < 0xB0 := cat_low (airs_step h2 h4).2.2.1
    refine .inr ⟨h1, h2, ?_, by rw [air low]; exact h4⟩
    rcases la with h | h
    · exact h.1
    · rcases ce with e | e
      · rw [← e, h.2.1] at low; exact absurd low (by decide)
      · exact absurd low (UInt8.not_lt.2 e.1)
  · refine .inl ⟨h0, ?_⟩
    refine la.resolve_left fun h => ?_
    rcases ce with e | e
    · rw [e] at h; exact absurd h.2 (UInt8.not_lt.2 h2)
    · rw [e.2] at h; exact absurd h.2 (by decide)

set_option maxHeartbeats 1000000 in
/-- **A whole frame.** -/
theorem Sky.frame {i a : Nat} {r r' : Ram} (s : Sky i a r) (hi : i < Smb.Exec.Launch.frames)
    (h : Halves launchLast.2 launch0 launchEffs1 launch3 launchEffs2 r r') : ∃ a', Sky (i + 1) a' r' := by
  have h31 : i < 31 := hi
  rcases h with h | ⟨z, kn, h, t⟩
  · -- the game is paused
    rcases h with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, b, _, _, h⟩
    · cases h
    · exact ⟨a, (s.keep h).stay hi⟩
    · rcases h with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩
      · cases h
      · cases h
      · cases h
  · rcases h with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨x, b, h0, ⟨o, st⟩, h⟩
    · cases h
    · cases h
    have sx := s.keep h0
    obtain ⟨a', m⟩ := sx.move hi o st
    obtain ⟨own, up⟩ := m.down kn h
    rcases t with ⟨h, _⟩ | ⟨h, _⟩ | ⟨p, q, t1, tk, _, t2⟩
    · cases h
    · cases h
    -- behind the collision nothing moves him
    have tail {c : UInt16} (hc : c ∈ launch3.held) (lt : c < 0x800) (n : inRanges timerRanges c = false) : r' c = z c :=
      (t2.1 c hc).trans ((tk.same c lt n).trans (t1.1 c hc))
    have rest : ∀ c ∈ colliding.held, r' c = b c := fun c hc =>
      (tail (by revert c; decide) (by revert c; decide) (by revert c; decide)).trans (own c (by revert c; decide))
    have dz : ∀ c ∈ digits, p c = x c := fun c hc =>
      (t1.1 c (by revert c; decide)).trans ((own c (by revert c; decide)).trans (st.same c (by revert c; decide) (by revert c; decide)))
    have ck : Clock (i + 1) r' := ((sx.clock.congr dz).tick (by omega) tk).congr fun c hc => t2.1 c (by revert c; decide)
    obtain ⟨z8, la⟩ := last_cells kn
    have u : Up a' r' := up.congr fun c hc => tail (by revert c; decide) (by revert c; decide) (by revert c; decide)
    have world : (hc x).L < 0xFF00 := by
      have := o.flat
      simp only [Smb.Level.Play.flat, Bool.and_eq_true, beq_iff_eq] at this
      simp only [HC.L, this.1.1.1.1.1.2, this.1.1.1.1.2]; decide
    have still : colliding.Still b r' := by
      refine ⟨rest, fun d hd => ?_⟩
      have e1 := tail (c := 0x1D) (by decide) (by decide) (by decide)
      have e2 := tail (c := 0x9F) (by decide) (by decide) (by decide)
      have e3 := tail (c := 0x433) (by decide) (by decide) (by decide)
      have e4 := tail (c := 0x0E) (by decide) (by decide) (by decide)
      have b8 : b 0x0E = 8 := (st.same _ (by decide) (by decide)).trans sx.engine
      have air9 : (z 0x9F = b 0x9F ∧ z 0x433 = b 0x433) ∨ (z 0x9F = 0 ∧ z 0x433 = 0) := by
        rcases la with l | l
        · refine .inl ?_
          rcases h with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, p, h1, ⟨rfl, h2⟩, _, h3⟩
          · exact ⟨h.1 _ (by decide), h.1 _ (by decide)⟩
          · cases h
          · have k1 := h3.2 (0xCE, .set [0xB0]) List.mem_cons_self
            have : 0xB0 ≤ z 0xCE := by
              rcases k1 with k | k
              · simp only at k; rw [k]; exact h2
              · have : z 0xCE = 0xB0 := by simpa [VS.mem] using k
                rw [this]; decide
            exact absurd l.2 (UInt8.not_lt.2 this)
        · exact .inr ⟨l.2.2.1, l.2.2.2⟩
      simp only [colliding, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rcases air9 with k | k
        · exact .inl (e2.trans k.1)
        · exact .inr (by simp [VS.mem, e2, k.1])
      · rcases air9 with k | k
        · exact .inl (e3.trans k.2)
        · exact .inr (by simp [VS.mem, e3, k.2])
      · right; rcases la with l | l <;> simp [VS.mem, e1, l.1]
      · exact .inl (e4.trans (z8.trans b8.symm))
    have g := (launch_moved sx.engine sx.steer world st still (.inl rfl)).1
    have ex : readX r' = readX b := readX_congr fun c hc => rest c (by revert c; decide)
    have ep : posn r' = posn b := posn_congr fun c hc => rest c (by revert c; decide)
    exact ⟨a', (tail (by decide) (by decide) (by decide)).trans z8, g, by rw [ex, ep]; exact m.run, by rw [ex, ep]; exact m.left, u, ck⟩

#print axioms Sky.frame
end Smb.Level.Play
