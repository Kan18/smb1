import Smb.Level.Play.OneMove
import Smb.Level.Room.WideFar
import Smb.Level.Surface.WideStart

/-!
# His distance from the screen's left edge on the way to the pole

The screen follows him by no more than he moves, so the distance `D` only gets smaller when he moves to the left or a wall pushes him there, and both cost time. `lean` is 384 `D` less his
place, and 128 more while he is slow: in every frame of normal control, in any area, it falls by at most the 640 that he could have gone (`move_lean`, `drift_lean`). So whoever is
at most 58 1/2 pixels behind 640 a frame has lost at most 39 pixels of the distance.

`left_carry`: from the exit pipe (distance 56) to the node it is at least 17, for everybody whom `Under` keeps. `$755`, by which the game decides whether to scroll, is not used; so this
says nothing better at the node itself.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface
open Smb.Bound.Opening33 (X readX raw source)
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (scC mvC)
open Smb.Model.Play
open Smb.Level.Room (Risen)
open Smb.Exec.PoleBase (sv)

/-! ## One run of his routine, in any area -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- A movement to the left costs 640 and what it goes back: enough for 384 a pixel. -/
theorem lean_c (a : HC) (v lock lr : UInt8) (ok : speedOk v = true) (e : edge a = true) (world : a.L < 0xFF00) (i : 4 ≤ a.D ∧ a.D ≤ 236) :
    let b := scC (mvC a v) lock lr
    (v < 128 → a.D ≤ b.D) ∧ a.D.toUInt32 * 384 + at32 b ≤ b.D.toUInt32 * 384 + at32 a + 640 ∧ a.D ≤ b.D + 3 ∧ b.L < 0xFF03 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, speedOk, HC.L, HC.R, HC.P, HC.D, pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [scC, mvC, movePlayerHorizontally, at32, HC.P, HC.L, HC.R, pos16]
  bv_decide

/-- His distance from the screen's left edge, in pixels. -/
def gap (r : Ram) : Nat := (hc r).D.toNat

/-- 128 while he is slow or moves to the left. -/
def slack (v : UInt8) : Int := if v ≤ 16 ∨ 128 ≤ v then 128 else 0
theorem slack_le (v : UInt8) : 0 ≤ slack v ∧ slack v ≤ 128 := by unfold slack; split <;> omega
theorem slack_zero : slack 0 = 128 := rfl

/-- **What never falls by more than 640 a frame.** -/
def lean (r : Ram) : Int := 384 * gap r - placeR r + slack (r 0x57)

variable {r r' c d y z : Ram}

theorem same_gap (e : ∀ a ∈ ([0x6D, 0x86, 0x400, 0x71A, 0x71C] : List UInt16), r' a = r a) : gap r' = gap r ∧ placeR r' = placeR r := by
  constructor
  · simp only [gap, hc, HC.D, HC.L, HC.P, e 0x6D (by decide), e 0x86 (by decide), e 0x71A (by decide), e 0x71C (by decide)]
  · simp only [placeR, e 0x6D (by decide), e 0x86 (by decide), e 0x400 (by decide)]
theorem drift_gap (h : Drift r r') : gap r' = gap r ∧ placeR r' = placeR r := same_gap fun a ha => h.own a (by revert a; decide)
theorem drift_lean (h : Drift r r') : lean r ≤ lean r' := by
  obtain ⟨e1, e2⟩ := drift_gap h
  unfold lean; rw [e1, e2]
  rcases h.speed with e | e <;> rw [e]
  · exact Int.le_refl _
  · have := slack_le (r 0x57); rw [slack_zero]; omega

/-- His speed cannot be slow in front of a frame and 40 behind it. -/
theorem slack_step {u v : UInt8} (ok : speedOk v = true) (s : v ≥ 0x80 ∨ v ≤ 2 ∨ (u < 0x80 ∧ v ≤ u + 2)) (p : v < 128) : 16 * sv v + slack u ≤ 640 := by
  have key : ∀ u v : UInt8, speedOk v = true → (v ≥ 0x80 ∨ v ≤ 2 ∨ (u < 0x80 ∧ v ≤ u + 2)) → v < 128 → v ≤ 40 ∧ ((u ≤ 16 ∨ 128 ≤ u) → v ≤ 18 ∨ 0x80 ≤ u) ∧ (0x80 ≤ u → v ≤ 2) := by
    intro u v; simp only [speedOk]; bv_decide
  obtain ⟨k1, k2, k3⟩ := key u v ok s p
  have k1 := UInt8.le_iff_toNat_le.1 k1
  have e : sv v = v.toNat := by unfold sv; rw [ite_eq_left p]
  rw [e]; unfold slack
  simp only [show (40 : UInt8).toNat = 40 from rfl] at k1
  split
  · rename_i h
    have : v ≤ 18 := (k2 h).elim id fun h => UInt8.le_trans (k3 h) (by decide)
    have := UInt8.le_iff_toNat_le.1 this
    simp only [show (18 : UInt8).toNat = 18 from rfl] at this
    omega
  · omega

/-- **His routine**: `v` is its speed. -/
theorem routine_gap (st : Play.Stepped c d) (s : Steer c) (e8 : c 0x0E = 8) (world : (hc c).L < 0xFF00) (i : Inside c) :
    d 0x57 = speed c ∧ placeR d = placeR c + 16 * sv (speed c) ∧ (1 ≤ gap d ∧ gap d ≤ 239 ∧ gap c ≤ gap d + 3) ∧ (hc d).L < 0xFF03 ∧
      384 * gap c - placeR c + slack (c 0x57) ≤ 384 * gap d - placeR d + 640 + if speed c < 128 then 0 else 128 := by
  have ag := st.agree (steady st.dry s)
  have hd : hc d = hc (moveRam c) := agree_hc ag
  obtain ⟨p1, p2, p3, p4⟩ := place_move st.dry.spring s.speed s.edge world i
  obtain ⟨lock, lr, hm⟩ := hc_move st.dry.spring
  have ok := speed_ok s.speed
  obtain ⟨k1, k2, k3, k4⟩ := lean_c (hc c) (speed c) lock lr ok s.edge world i
  rw [← hm, ← hd] at k1 k2 k3 k4
  rw [← hd] at p3 p4
  have pl : placeR d = placeR (moveRam c) := by simp only [placeR, ag 0x6D (by decide), ag 0x86 (by decide), ag 0x400 (by decide)]
  have p2 := pl.trans p2
  have p3 := UInt16.le_iff_toNat_le.1 p3
  have p4 := UInt16.le_iff_toNat_le.1 p4
  have i1 := UInt16.le_iff_toNat_le.1 i.1
  have i2 := UInt16.le_iff_toNat_le.1 i.2
  have k3 := UInt16.le_iff_toNat_le.1 k3
  have k2 := UInt32.le_iff_toNat_le.1 k2
  have a1 := at32_place c
  have a2 := at32_place d
  have b1 : placeR c < 65536 * 256 := by
    have h1 := (c 0x6D).toNat_lt; have h2 := (c 0x86).toNat_lt; have h3 := (c 0x400).toNat_lt
    unfold placeR; omega
  have b2 : placeR d < 65536 * 256 := by
    have h1 := (d 0x6D).toNat_lt; have h2 := (d 0x86).toNat_lt; have h3 := (d 0x400).toNat_lt
    unfold placeR; omega
  simp only [UInt16.toNat_add, UInt32.toNat_add, UInt32.toNat_mul, UInt16.toNat_toUInt32, show (1 : UInt16).toNat = 1 from rfl, show (239 : UInt16).toNat = 239 from rfl,
    show (3 : UInt16).toNat = 3 from rfl, show (4 : UInt16).toNat = 4 from rfl, show (236 : UInt16).toNat = 236 from rfl, show (384 : UInt32).toNat = 384 from rfl,
    show (640 : UInt32).toNat = 640 from rfl] at p3 p4 i1 i2 k3 k2
  rw [Nat.mod_eq_of_lt (by omega : (hc d).D.toNat + 3 < 2 ^ 16)] at k3
  refine ⟨(ag 0x57 (by decide)).trans p1, p2, ⟨p3, p4, k3⟩, k4, ?_⟩
  have sp := Smb.Bound.Opening33.read_raw (source c)
  rw [Stride.source_x] at sp
  have acc : speed c ≥ 0x80 ∨ speed c ≤ 2 ∨ (c 0x57 < 0x80 ∧ speed c ≤ c 0x57 + 2) := by
    obtain ⟨_, _, c0E, _⟩ := source_cells c e8
    rw [c0E, e8] at sp
    have e : speed c = (Smb.Bound.Opening33.stepX (readX c) (source c 0x1D) (source c 0x0C) (source c 0x74E) (source c 0x0A) (source c 0x783) 8 (source c 0x6FC) (source c 0x490)).v := by
      rw [← sp]; rfl
    have := Room.stepX_speed (readX c) (source c 0x1D) (source c 0x0C) (source c 0x0A) (source c 0x783) (source c 0x6FC) (source c 0x490) (source c 0x74E) s.speed (by rw [← e]; exact ok)
    rw [← e] at this; exact this
  unfold gap
  split
  · rename_i lt
    have g := UInt16.le_iff_toNat_le.1 (k1 lt)
    have := slack_step ok acc lt
    omega
  · have := slack_le (c 0x57)
    omega

private theorem back_c (p l : UInt16) (h : 1 ≤ p - l ∧ p - l ≤ 239) (w : l < 0xFF03) : 1 ≤ p ∧ p < 0xFFF3 ∧ l < p := by bv_decide

/-- **The push**: to the left only if he moves to the right or stands. -/
theorem push_gap (p : Push.Pushed y z) (g : 1 ≤ gap y ∧ gap y ≤ 239) (world : (hc y).L < 0xFF03) :
    (z 0x57 = y 0x57 ∧ gap z = gap y ∧ placeR z = placeR y) ∨
      z 0x57 = 0 ∧ (y 0x57 < 128 ∧ gap z + 1 = gap y ∧ placeR z + 256 = placeR y ∨ gap z = gap y + 1 ∧ placeR z = placeR y + 256) := by
  obtain ⟨same, ways⟩ := p
  have eL : (hc z).L = (hc y).L := by simp only [hc, HC.L, same 0x71A (by decide), same 0x71C (by decide)]
  have e4 : z 0x400 = y 0x400 := same _ (by decide)
  have pz := px_pos z
  have py := px_pos y
  obtain ⟨w1, w2, w3⟩ := back_c (hc y).P (hc y).L ⟨UInt16.le_iff_toNat_le.2 g.1, UInt16.le_iff_toNat_le.2 g.2⟩ world
  have w1 := UInt16.le_iff_toNat_le.1 w1
  have w2 := UInt16.lt_iff_toNat_lt.1 w2
  have w3 := UInt16.lt_iff_toNat_lt.1 w3
  have lt := (hc y).L.toNat_lt
  have lz := (hc z).P.toNat_lt
  simp only [show (1 : UInt16).toNat = 1 from rfl, show (0xFFF3 : UInt16).toNat = 65523 from rfl] at w1 w2
  have pl (r : Ram) : placeR r = 256 * (Push.px r : Int) + (r 0x400).toNat := by unfold placeR Push.px; omega
  rcases ways with ⟨a, b, c⟩ | ⟨a, ⟨v, b⟩ | ⟨_, b⟩⟩
  · obtain ⟨g1, g2⟩ := same_gap (r := y) (r' := z) fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact b
      · exact c
      · exact e4
      · exact same _ (by decide)
      · exact same _ (by decide)
    exact .inl ⟨a, g1, g2⟩
  · have b' : (hc z).P.toNat + 1 = (hc y).P.toNat := by omega
    refine .inr ⟨a, .inl ⟨by revert v; generalize y 0x57 = u; intro v; bv_decide, ?_, ?_⟩⟩
    · simp only [gap, HC.D, eL, UInt16.toNat_sub]; omega
    · rw [pl, pl, e4]; omega
  · have b' : (hc z).P.toNat = (hc y).P.toNat + 1 := by omega
    refine .inr ⟨a, .inr ⟨?_, ?_⟩⟩
    · simp only [gap, HC.D, eL, UInt16.toNat_sub]; omega
    · rw [pl, pl, e4]; omega

/-- **A frame of normal control in which he starts between the screen's edges**, in any area: `lean` falls by at most 640, and the distance by at most 4 pixels. -/
theorem move_lean (h : OneMove r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (i : Inside r) :
    lean r ≤ lean r' + 640 ∧ gap r ≤ gap r' + 4 ∧ gap r' ≤ 240 ∧ (hc r').L < 0xFF03 := by
  obtain ⟨c, d, y, z, h1, h2, h3, h4, h5⟩ := h.run
  have own {a : UInt16} (ha : a ∈ mine) := h1.drift.own a ha
  have eD : (hc c).D = (hc r).D := by
    simp only [hc, HC.D, HC.L, HC.P, own (a := 0x6D) (by decide), own (a := 0x86) (by decide), own (a := 0x71A) (by decide), own (a := 0x71C) (by decide)]
  have eL : (hc c).L = (hc r).L := by simp only [hc, HC.L, own (a := 0x71A) (by decide), own (a := 0x71C) (by decide)]
  have gc := h1.drift.hale g
  have S : Steer c := ⟨(h1.keep _ (by decide)).trans z0, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
  obtain ⟨n1, _, n3, n4, n5⟩ := routine_gap h2 S ((h1.keep _ (by decide)).trans e8) (by rw [eL]; exact world) (by unfold Inside; rw [eD]; exact i)
  obtain ⟨a1, a2⟩ := drift_gap h1.drift
  rw [a1, a2, h1.keep _ (by decide)] at n5
  rw [a1] at n3
  have near {a : UInt16} (ha : a ∈ colliding.held) := h3.col.1 a ha
  obtain ⟨b1, b2⟩ := same_gap (r := d) (r' := y) fun a ha => near (by revert a; decide)
  have y57 : y 0x57 = speed c := (near (by decide)).trans n1
  have yL : (hc y).L = (hc d).L := by simp only [hc, HC.L, near (a := 0x71A) (by decide), near (a := 0x71C) (by decide)]
  have d1 := drift_lean h5
  obtain ⟨d2, _⟩ := drift_gap h5
  have oL {a b : Ram} (e : ∀ i ∈ ([0x71A, 0x71C] : List UInt16), b i = a i) : (hc b).L = (hc a).L := by
    simp only [hc, HC.L, e 0x71A (by decide), e 0x71C (by decide)]
  have zL : (hc r').L = (hc y).L := (oL fun a ha => h5.own a (by revert a; decide)).trans (oL fun a ha => by
    rcases h4 with rfl | p
    · rfl
    · exact p.1 a (by revert a; decide))
  have w : (z 0x57 = y 0x57 ∧ gap z = gap y ∧ placeR z = placeR y) ∨
      z 0x57 = 0 ∧ (y 0x57 < 128 ∧ gap z + 1 = gap y ∧ placeR z + 256 = placeR y ∨ gap z = gap y + 1 ∧ placeR z = placeR y + 256) := by
    rcases h4 with rfl | p
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact push_gap p (by rw [b1]; exact ⟨n3.1, n3.2.1⟩) (by rw [yL]; exact n4)
  rw [y57, b1, b2] at w
  have key : lean r ≤ lean z + 640 := by
    unfold lean
    have s1 := slack_le (z 0x57)
    rcases w with ⟨w1, w2, w3⟩ | ⟨w1, ⟨w0, w2, w3⟩ | ⟨w2, w3⟩⟩
    · split at n5
      · omega
      · rename_i ge
        have : slack (z 0x57) = 128 := by rw [w1]; unfold slack; rw [ite_eq_left (.inr (UInt8.not_lt.1 ge))]
        omega
    · rw [ite_eq_left w0] at n5
      rw [w1, slack_zero]; omega
    · rw [w1, slack_zero]
      split at n5 <;> omega
  exact ⟨by omega, by omega, by omega, by rw [zL, yL]; exact n4⟩

/-! ## A frame on the surface -/

/-- **`one_move` for both stages of the surface.** -/
theorem Stage.one_move {F : Nat → X → Nat → Prop} {N n m : Nat} {c c' : Plan.Core} (R : Runner 3155 N F) (hn : n < N) (hN : N ≤ 1302) (h : Stage F n c)
    (u : Unjolted F n c.p.ram) (t : Tick oneOne c m c') : NoMove c.p.ram c'.p.ram ∨ OneMove c.p.ram c'.p.ram := by
  rcases h with ⟨g, ld, le⟩ | g
  · have x := Area.Checks.one_move walk_checks R hn (c' := c') (m := m) g.entry u (b := 3066) (l := 40 + 3 * n) ⟨fun _ => ld, fun _ => le, g.low, g.high⟩ (fun _ => by decide) (by omega)
    rw [walk_spec] at x
    exact x t
  · have x := Area.Checks.one_move near_checks R hn (c' := c') (m := m) g.entry u (b := 0) (l := 40 + 3 * n) ⟨fun i => i.elim, fun i => i.elim, g.low, g.high⟩ (fun i => i.elim) (by omega)
    rw [near_spec] at x
    exact x t

/-! ## From the exit pipe to the node -/

/-- With the distance 56 at pixel 2616, and `k` frames later. -/
structure Left (k : Nat) (_ : Nat) (c : Plan.Core) : Prop where
  room : 384 * 56 - 2616 * 256 ≤ lean c.p.ram + 640 * k
  count : k ≤ 231
  near : 801280 - 640 * (231 - k : Nat) ≤ placeR c.p.ram

theorem Left.gap {k q : Nat} {c : Plan.Core} (h : Left k q c) : 13 ≤ gap c.p.ram := by
  have a := h.room; have b := h.near; have := h.count
  have := slack_le (c.p.ram 0x57)
  unfold lean at a
  omega

private theorem pace_c (a : HC) (i : 1 ≤ a.D ∧ a.D ≤ 240) (world : a.L < 0xFF03) : q32 a = at32 a := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [q32, at32, HC.L, HC.P, HC.D, pos16] at *
  bv_decide
theorem pace_gap {r : Ram} (h : 1 ≤ Wide.gap r ∧ Wide.gap r ≤ 240) (world : (hc r).L < 0xFF03) : (pace r : Int) = placeR r := by
  unfold pace
  rw [pace_c _ ⟨UInt16.le_iff_toNat_le.2 h.1, UInt16.le_iff_toNat_le.2 h.2⟩ world]; exact at32_place r

/-- One frame, paused or not. -/
theorem Known.moves {k q : Nat} {c c' : Plan.Core} (hk : k < 231) (K : Known k q c) (t : Tick oneOne c 1 c') : (hc c.p.ram).L < 0xFF00 ∧ (NoMove c.p.ram c'.p.ram ∨ OneMove c.p.ram c'.p.ram) := by
  have w {r : Ram} (h : Scroll.screen r < 3155) : (hc r).L < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by rw [← screen_left]; exact Nat.lt_trans h (by decide))
  rcases K.stage.phase_of.unjolted K.does with u | u
  · exact ⟨w (screen_short approaching (show 1031 + k < 1262 by omega) u), Stage.one_move approaching (show 1031 + k < 1262 by omega) (by decide) K.stage u t⟩
  · have s : Stage Behind58 (1031 + k) c := K.stage.swap fun _ _ => u.run _ (.inl rfl)
    have R : Runner 3155 1262 Behind58 := behind58 (N := 1262) (by decide)
    exact ⟨w (screen_short R (show 1031 + k < 1262 by omega) u), Stage.one_move R (show 1031 + k < 1262 by omega) (by decide) s u t⟩

/-- **On the way he is at least 15 pixels right of the screen's left edge.** -/
theorem left_carry : Carry Left fun r => 13 ≤ gap r where
  start {q c} _ h := by
    have e : gap c.p.ram = 56 := by
      simp only [gap, HC.D, HC.L, HC.P, hc, h.cells (a := 0x71A) (v := 0x0A) (by decide), h.cells (a := 0x71C) (v := 0) (by decide),
        h.cells (a := 0x6D) (v := 0x0A) (by decide), h.cells (a := 0x86) (v := 0x38) (by decide)]
      decide
    have p : placeR c.p.ram = 2616 * 256 := by
      unfold placeR
      rw [h.cells (a := 0x6D) (v := 0x0A) (by decide), h.cells (a := 0x86) (v := 0x38) (by decide), h.cells (a := 0x400) (v := 0) (by decide)]
      decide
    have := slack_le (c.p.ram 0x57)
    exact ⟨by unfold lean; rw [e, p]; omega, by omega, by rw [p]; decide⟩
  stay {k q c c'} hk K Z t h9 e8' z' near := by
    obtain ⟨w, m | m⟩ := K.moves hk t
    · obtain ⟨_, p⟩ := drift_gap m.drift
      have := drift_lean m.drift; have := Z.room
      exact ⟨by omega, by omega, by rw [p]; exact Z.near⟩
    · have := m.count; rw [h9] at this; exact (Smb.Level.Pipe.up_one rfl this).elim
  next {k q c c'} hk K Z t h9 e8' z' near := by
    obtain ⟨w, m | m⟩ := K.moves hk t
    · have := m.count; exact (Smb.Level.Pipe.up_one this h9).elim
    · have hale : Hale c.p.ram := (K.stage.phase_of.unjolted K.does).elim (·.hale) (·.hale)
      have size : c.p.ram 0x70B = 0 := (K.stage.phase_of.unjolted K.does).elim (·.size) (·.size)
      obtain ⟨a, b, d, e⟩ := move_lean m hale size K.does w K.posed.inside
      have g := Z.gap
      have p := pace_gap ⟨by omega, d⟩ e
      have := Z.room
      exact ⟨by omega, by omega, by rw [← p]; omega⟩
  says := Left.gap

/-- The half of `Inside` that this gives; what is left of it is `gap ≤ 236`. -/
theorem inside_of {r : Ram} (h : 13 ≤ gap r) (h' : gap r ≤ 236) : Inside r :=
  ⟨UInt16.le_iff_toNat_le.2 (Nat.le_trans (by decide) h), UInt16.le_iff_toNat_le.2 h'⟩

/-- **`Inside` from the right side alone.** -/
theorem inside_carry {Z : Nat → Smb.Level.Cls} (R : Carry Z fun r => gap r ≤ 236) : Carry (fun k q c => Left k q c ∧ Z k q c) Inside :=
  { left_carry.and R with says := fun h => inside_of h.1.gap (R.says h.2) }

#print axioms move_lean
#print axioms Stage.one_move
#print axioms left_carry
#print axioms inside_carry
end Smb.Level.Surface.Wide
