import Smb.Level.Surface.WideWhole
import Smb.Level.Surface.LagEdge
import Smb.Level.Play.LagMove
import Smb.Level.Play.LagTwin

/-!
# Who has the screen far behind him comes late: a frame of normal control is one movement

`spotOf r`: the numbers of `Lag` in a RAM. `Gait r`: if he moves, `$45` is his direction and `$700` his speed. `lag_move`: a frame of normal control (`SeeCore`, at any size) keeps `Gait`, and it is `Go` from `spotOf r`, and
then nothing, a stop (`Halt`) or a push (`Shove`). `slow_frame`: so it takes `Slow` one movement further. Asked for: `$723` = 0 (the screen is free to scroll), and where a push can have taken place (`Walls`), as a fact about
the state behind his routine. `same_place`: that state's place does not depend on which account of the frame one has: its cells `$700` and `$400` say it.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (scC mvC)
open Smb.Model.Play
open Smb.Level.Room (lower)
open Smb.Bound.Opening33 (X readX stepX stopped source raw)
open Smb.Level.Play.Lag

/-- **His numbers.** -/
def spotOf (r : Ram) : Lag.Spot := spotX (placeR r) (hc r).L.toNat (r 0x785).toNat (readX r)
/-- `$45` and `$700` are those of his speed, if he moves. -/
def Gait (r : Ram) : Prop := gait (readX r) = true

theorem spot_dist (r : Ram) : (spotOf r).dist = dist r := by
  have := place_px r
  show placeR r / 256 - (hc r).L.toNat = _; omega

variable {r r' c d y z : Ram}

/-- The buttons, as the physics finds them, in normal control or while he is hurt. -/
theorem source_pressed (e8 : c 0x0E = 8 ∨ c 0x0E = 0xA) : pressed (source c 0x1D) (source c 0x0C) (source c 0x6FC) ∧ (source c 0x0E = 8 ∨ source c 0x0E = 0xA) := by
  have e : (c 0x0E == 0x0B) = false := by rcases e8 with h | h <;> rw [h] <;> decide
  let q := crouchApply (ctrlInApply c)
  have hq (i : UInt16) (h : i ∈ ([0x490, 0x74E, 0x0E, 0x783, 0x0A, 0x6FC, 0x0C] : List UInt16)) : source c i = q i := jump_keep q i h
  have q1D : q 0x1D = c 0x1D := by simp (config := { decide := true }) [q, crouchApply, ctrlInApply, e]
  have q0E : q 0x0E = c 0x0E := by simp (config := { decide := true }) [q, crouchApply, ctrlInApply, e]
  have q6 : q 0x6FC = ctrlInJoy c := by simp (config := { decide := true }) [q, crouchApply, ctrlInApply, e]
  have q0C : q 0x0C = bif ctrlInDown c then 0 else ctrlInJoy c &&& 3 := by simp (config := { decide := true }) [q, crouchApply, ctrlInApply, e]
  have s1D : source c 0x1D = 1 ∨ source c 0x1D = c 0x1D := (jump_1D q).imp id (·.trans q1D)
  rw [hq 0x0C (by decide), hq 0x6FC (by decide), hq 0x0E (by decide), q0C, q6, q0E]
  refine ⟨⟨?_, fun h => ?_⟩, e8⟩
  · generalize ctrlInJoy c = j
    cases ctrlInDown c <;> simp only [Bool.cond_true, Bool.cond_false] <;> bv_decide
  · have r0 : c 0x1D = 0 := by
      rcases s1D with k | k
      · rw [k] at h; exact absurd h (by decide)
      · exact k.symm.trans h
    unfold ctrlInDown
    rw [r0]
    generalize ctrlInJoy c = j
    cases h4 : (j &&& 4 != 0) <;> cases h3 : (j &&& 3 != 0) <;> simp_all

/-- The physics asks of `$0E` only whether it is 7. -/
theorem step_task (x : X) (st lr area ab timer sb coll : UInt8) : stepX x st lr area ab timer 0xA sb coll = stepX x st lr area ab timer 8 sb coll := by
  have e (i : XPhysIn) (h : i.engine ≠ 7) (k : XPhysIn) (g : k = { i with engine := 8 }) : xPhysics i = xPhysics k := by
    subst g; unfold xPhysics; simp only [h, show ¬ (8 : UInt8) = 7 by decide, ite_false]
  unfold stepX
  rw [e ⟨st, x.xa, area, lr, x.md, ab, timer, x.rs, 0xA, x.face⟩ (by show (0xA : UInt8) ≠ 7; decide) _ rfl]

/-- **The cells of his speed behind his routine**, with the buttons of the frame. -/
theorem routine_cells (st : Play.Stepped c d) (S : Steer c) (e8 : c 0x0E = 8 ∨ c 0x0E = 0xA) : ∃ g lr area ab timer sb coll, pressed g lr sb ∧ speed c = (stepX (readX c) g lr area ab timer 8 sb coll).v ∧
    readX d = Lag.after (readX c) g lr area ab timer sb coll (d 0x57) ∧ (d 0x57 = speed c ∨ d 0x57 = 0) := by
  have ag := st.agree (steady st.dry S)
  have g {i : UInt16} (hi : Mcell i = true) : d i = moveRam c i := ag i hi
  have sp := Smb.Bound.Opening33.read_raw (source c)
  obtain ⟨pr, m⟩ := source_pressed e8
  have sp : readX (raw (source c)) = stepX (readX c) (source c 0x1D) (source c 0x0C) (source c 0x74E) (source c 0x0A) (source c 0x783) 8 (source c 0x6FC) (source c 0x490) := by
    rw [sp, Stride.source_x]
    rcases m with m | m <;> rw [m]
    exact step_task ..
  refine ⟨source c 0x1D, source c 0x0C, source c 0x74E, source c 0x0A, source c 0x783, source c 0x6FC, source c 0x490, pr, by rw [← sp]; rfl, ?_, ?_⟩
  · have a : readX d = readX (moveRam c) := by
      simp only [readX, g (i := 0x57) (by decide), g (i := 0x705) (by decide), g (i := 0x33) (by decide), g (i := 0x45) (by decide), g (i := 0x700) (by decide), g (i := 0x703) (by decide)]
    rw [a, Stride.x_move, sp, ← g (i := 0x57) (by decide)]; rfl
  · rw [g (i := 0x57) (by decide)]
    obtain ⟨lr, hm⟩ := hc_moved st.dry.spring
    have e : moveRam c 0x57 = (hc (moveRam c)).spd := rfl
    rw [e, hm]; exact scC_spd (mvC (hc c) (speed c)) _ lr

/-- Who does not go to the right behind it has no speed to the right. -/
theorem back_of_45 {x : X} {g lr area ab timer sb coll v : UInt8} (h : (Lag.after x g lr area ab timer sb coll v).md ≠ 1) : swift (stepX x g lr area ab timer 8 sb coll) ≤ 255 := by
  refine swift_slow.2 ?_
  unfold Lag.after stopped at h
  generalize stepX x g lr area ab timer 8 sb coll = y at *
  obtain ⟨v, f, a, md, b, c⟩ := y
  simp only [bne] at *
  bv_decide

/-- **His routine is `Go`**: from `c` to `d`; `v` is the speed `$57` that is left behind it. -/
theorem routine_lag (st : Play.Stepped c d) (S : Steer c) (e8 : c 0x0E = 8 ∨ c 0x0E = 0xA) (world : (hc c).L < 0xFF00) (low : 16 ≤ (hc c).L.toNat) (R : Ran c d) (G : Gait c) (u : c 0x723 = 0) {k k' : Nat}
    (hk : 2 ≤ k → c 0x785 ≠ 0) (hk1 : k ≤ 1 → c 0x785 = 0) (hk' : k' ≤ k - 1) :
    Gait d ∧ ∃ t, Go (spotX (placeR c) (hc c).L.toNat k (readX c)) (spotX (placeR d) (hc d).L.toNat k' (readX d)) t ∧ (d 0x45 ≠ 1 → t ≤ 255) := by
  obtain ⟨lr, hm⟩ := hc_moved st.dry.spring
  have ag := st.agree (steady st.dry S)
  have hd : hc d = scC (mvC (hc c) (speed c)) (c 0x723) lr := (agree_hc ag).trans hm
  have ok := speed_ok S.speed
  have low' : 16 ≤ (hc c).L := UInt16.le_iff_toNat_le.2 low
  have p1 := edge_place (hc c) (speed c) (c 0x723) lr ok S.edge world low' S.shown
  have p2 := edge_stop (hc c) (speed c) (c 0x723) lr ok S.edge world low' S.shown
  simp only at p1 p2
  rw [← hd] at p1 p2
  have esp : (hc d).spd = d 0x57 := rfl
  obtain ⟨g, lr', area, ab, timer, sb, coll, pr, sv, xd, hv⟩ := routine_cells st S e8
  rw [sv] at hv p1
  refine ⟨by unfold Gait; rw [xd]; exact law_gait _ _ _ _ _ _ _ _ G S.speed pr _ hv, swift (stepX (readX c) g lr' area ab timer 8 sb coll), ?_, fun h => ?_⟩
  rotate_left
  · have e : d 0x45 = (readX d).md := rfl
    rw [e, xd] at h; exact back_of_45 h
  -- the place in numbers
  have a1 := at32_place c
  have a2 := at32_place d
  have b1 : placeR c < 65536 * 256 := by
    have h1 := (c 0x6D).toNat_lt; have h2 := (c 0x86).toNat_lt; have h3 := (c 0x400).toNat_lt
    unfold placeR; omega
  have hLd := (hc d).L.toNat_lt
  have rimN : ((hc d).L.toUInt32 * 256 + 255).toNat = (hc d).L.toNat * 256 + 255 := by
    rw [UInt32.toNat_add, UInt32.toNat_mul, UInt16.toNat_toUInt32]
    simp only [show (256 : UInt32).toNat = 256 from rfl, show (255 : UInt32).toNat = 255 from rfl]; omega
  have dc := place_px c
  have dd := place_px d
  have R1 := R.edge.1
  rw [xd]
  refine Go.of G S.speed pr hv (by omega) ?_ (fun h => ?_) (fun h => ?_) ?_ (fun h => ?_) hk'
  · exact R.moves.imp (fun h => by omega) fun h => by omega
  · have := (R.kept (hk h)).1; omega
  · have := R.follow u (hk1 h); omega
  · rcases p1 with h | h
    · refine .inl ?_
      have h := UInt32.le_iff_toNat_le.1 h
      split at h <;> rename_i g
      · have g' := UInt8.lt_iff_toNat_lt.1 g
        rw [ite_eq_left g]
        rw [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32] at h
        simp only [show (16 : UInt32).toNat = 16 from rfl, show (128 : UInt8).toNat = 128 from rfl] at h g'; omega
      · rw [ite_eq_right g]
        rw [UInt32.toNat_add] at h
        simp only [show (0 : UInt32).toNat = 0 from rfl] at h; omega
    · have h := UInt32.le_iff_toNat_le.1 h
      rw [rimN] at h; exact .inr (by omega)
  · rcases p2 h with h | h | h
    · have h := UInt32.le_iff_toNat_le.1 h; exact .inl (by omega)
    · have h := UInt32.le_iff_toNat_le.1 h
      rw [rimN] at h; exact .inr (.inl (by omega))
    · refine .inr (.inr ?_)
      have g : (hc d).D.toNat = ((hc d).P - (hc d).L).toNat := rfl
      rw [h, UInt16.toNat_sub, show (239 : UInt16).toNat = 239 from rfl] at g
      have px := px_pos d
      have hP := (hc d).P.toNat_lt
      have sh := R.shown
      have : dist d = Push.px d - (hc d).L.toNat := rfl
      omega

/-- **Two accounts of a frame**: from states with his cells and the screen's as in `r` (`Drift`), to two that have the same `$700` and `$400`. They have the same place. -/
theorem same_place {a b p q : Ram} (st : Play.Stepped a p) (S : Steer a) (a8 : a 0x0E = 8) (st' : Play.Stepped b q) (S' : Steer b) (b8 : b 0x0E = 8) (G : Gait a)
    (same : ∀ i ∈ [0x57, 0x755, 0x785, 0x723] ++ mine, b i = a i) (x : q 0x700 = p 0x700) (f : q 0x400 = p 0x400) : placeR q = placeR p := by
  obtain ⟨lr, hm⟩ := hc_moved st.dry.spring
  obtain ⟨lr', hm'⟩ := hc_moved st'.dry.spring
  have hp : hc p = scC (mvC (hc a) (speed a)) (a 0x723) lr := (agree_hc (st.agree (steady st.dry S))).trans hm
  have hq : hc q = scC (mvC (hc b) (speed b)) (b 0x723) lr' := (agree_hc (st'.agree (steady st'.dry S'))).trans hm'
  have eb : hc b = { hc a with fc := b 9 } := by
    have e {i : UInt16} (hi : i ∈ [0x57, 0x755, 0x785, 0x723] ++ mine) : b i = a i := same i hi
    simp only [hc, e (i := 0x6D) (by decide), e (i := 0x86) (by decide), e (i := 0x400) (by decide), e (i := 0x71A) (by decide), e (i := 0x71C) (by decide), e (i := 0x71B) (by decide), e (i := 0x71D) (by decide),
      e (i := 0x3A1) (by decide), e (i := 0x57) (by decide), e (i := 0x6FF) (by decide), e (i := 0x755) (by decide), e (i := 0x785) (by decide)]
  have xb : readX b = readX a := by
    have e {i : UInt16} (hi : i ∈ [0x57, 0x755, 0x785, 0x723] ++ mine) : b i = a i := same i hi
    simp only [readX, e (i := 0x57) (by decide), e (i := 0x705) (by decide), e (i := 0x33) (by decide), e (i := 0x45) (by decide), e (i := 0x700) (by decide), e (i := 0x703) (by decide)]
  obtain ⟨g1, l1, a1, b1, t1, s1, c1, pr1, v1, x1, _⟩ := routine_cells st S (.inl a8)
  obtain ⟨g2, l2, a2, b2, t2, s2, c2, pr2, v2, x2, _⟩ := routine_cells st' S' (.inl b8)
  rw [xb] at v2 x2
  have sub (h : HC) (v lock lr : UInt8) : (scC (mvC h v) lock lr).sub = h.sub + v <<< 4 := by
    simp only [scC, mvC, movePlayerHorizontally]; bv_decide
  have f1 : p 0x400 = (hc a).sub + speed a <<< 4 := (congrArg HC.sub hp).trans (sub ..)
  have f2 : q 0x400 = (hc a).sub + speed b <<< 4 := by rw [eb] at hq; exact (congrArg HC.sub hq).trans (sub ..)
  have low : speed a <<< 4 = speed b <<< 4 := by
    rw [f1, f2] at f
    generalize (hc a).sub = u at f; generalize speed a <<< 4 = v at *; generalize speed b <<< 4 = w at *; bv_decide
  have size : (stepX (readX a) g1 l1 a1 b1 t1 8 s1 c1).xa = (stepX (readX a) g2 l2 a2 b2 t2 8 s2 c2).xa :=
    ((congrArg X.xa x1).symm.trans (show p 0x700 = q 0x700 from x.symm)).trans (congrArg X.xa x2)
  have v : speed b = speed a := by
    rw [v1, v2] at low ⊢
    exact (twin_speed (readX a) g1 l1 a1 b1 t1 s1 c1 g2 l2 a2 b2 t2 s2 c2 G S.speed pr1 pr2 low size).symm
  rw [v, eb, same 0x723 (by decide)] at hq
  have p6 : q 0x6D = p 0x6D := (congrArg HC.pg hq).trans (congrArg HC.pg hp).symm
  have p8 : q 0x86 = p 0x86 := (congrArg HC.px hq).trans (congrArg HC.px hp).symm
  unfold placeR; rw [p6, p8, f]

theorem block_shove {C : Course} {P t X X' L : Int} {k k' : Nat} {x y : Smb.Bound.Opening33.X} (h : 256 * P ≤ X) (w : X' = X - 256 ∨ t ≤ 255 ∧ X' = X + 256) (s : 0 ≤ swift y ∧ swift y ≤ 255) :
    Shove C P t (spotX X L k x) (spotX X' L k' y) := .inr ⟨h, w, rfl, s⟩

/-- **Where a push can have taken place**: `x` is his place behind his routine, `r'` the end of the frame. There was none; or it has left him at pixel `W` or left of it; or he was at pixel `P` or further, and if it was to the
right he was not on his way to the right. -/
def Walls (W P x : Int) (r' : Ram) : Prop := placeR r' = x ∨ placeR r' < 256 * (W + 1) ∨ 256 * P ≤ x ∧ (placeR r' = x + 256 → r' 0x45 ≠ 1)

/-- The state in front of his routine, and the one behind it, in a frame from `r` to `r'`. -/
structure Between (r r' c d : Ram) : Prop where
  ready : Play.Ready r c
  lock : c 0x723 = r 0x723
  side : c 0x785 = lower (r 0x785)
  seen : c 0x755 = r 0x755
  step : Play.Stepped c d
  marks : ∀ i ∈ ([0x45, 0x700, 0x400] : List UInt16), r' i = d i

/-- **A frame of normal control is one movement**: his routine to `c`, and then nothing, a stop or a push. -/
theorem lag_move (h : SeeCore r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (low : 16 ≤ (hc r).L.toNat) (s : Read r) (G : Gait r) (u : r 0x723 = 0)
    {C : Course} {P : Int} (w : ∀ c d, Between r r' c d → Walls C.wall P (placeR d) r') : Gait r' ∧ ∃ c t, Go (spotOf r) c t ∧ (spotOf r' = c ∨ Halt c (spotOf r') ∨ Shove C P t c (spotOf r')) := by
  obtain ⟨c, d, y, z, h1, hl, ht, hs, h2, h3, h4, h5, h6, h7⟩ := h.run
  obtain ⟨a1, a2, a3⟩ := dist_drift h1.drift
  have gc := h1.drift.hale g
  have S : Steer c := ⟨(h1.keep _ (by decide)).trans z0, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
  have c8 := (h1.keep 0x0E (by decide)).trans e8
  have wc : (hc c).L < 0xFF00 := by rw [a2]; exact world
  have lc : 16 ≤ (hc c).L.toNat := by rw [a2]; exact low
  have rc : c 0x785 = 0 → ((c 0x755).toNat : Int) ≤ dist c + 4 ∧ dist c ≤ (c 0x755).toNat + 4 := by
    intro t
    rw [hs, a1]
    refine s.resolve_left fun k => ?_
    rw [ht] at t
    have ne : r 0x785 ≠ 0 := fun e => by rw [e] at k; exact absurd k (by decide)
    have := lower_nat ne
    rw [t] at this
    simp only [show (0 : UInt8).toNat = 0 from rfl] at this
    omega
  have R := routine_whole h2 S wc lc rc
  -- in front of it he is as he was
  have xc : readX c = readX r := by
    have e {i : UInt16} (hi : i ∈ mine) : c i = r i := h1.drift.own i hi
    simp only [readX, h1.keep 0x57 (by decide), e (i := 0x705) (by decide), e (i := 0x33) (by decide), e (i := 0x45) (by decide), e (i := 0x700) (by decide), e (i := 0x703) (by decide)]
  have down : (lower (r 0x785)).toNat = (r 0x785).toNat - 1 := by
    by_cases q : r 0x785 = 0
    · rw [q]; rfl
    · have := lower_nat q; omega
  have t0 : c 0x785 = 0 ↔ (r 0x785).toNat - 1 = 0 := by
    rw [ht, ← down]; exact ⟨fun h => by rw [h]; rfl, fun h => UInt8.toNat_inj.1 h⟩
  obtain ⟨gd, t, go, back⟩ := routine_lag h2 S (.inl c8) wc lc R (by unfold Gait; rw [xc]; exact G) (hl.trans u) (k := (r 0x785).toNat) (k' := (c 0x785).toNat)
    (fun k h => by have := t0.1 h; omega) (fun k => t0.2 (by omega)) (by rw [ht, down]; omega)
  rw [a3, a2, xc] at go
  -- behind it
  have near {a : UInt16} (ha : a ∈ colliding.held) := h3.col.1 a ha
  obtain ⟨b1, b2, b3⟩ := dist_same (r := d) (r' := y) fun a ha => near (by revert a; decide)
  have y57 : y 0x57 = d 0x57 := near (by decide)
  have ld := R.edge.2
  have w' := UInt16.lt_iff_toNat_lt.1 wc
  simp only [show (0xFF00 : UInt16).toNat = 65280 from rfl] at w'
  obtain ⟨q1, q2⟩ := shoved_whole h4 h5 h7 (by rw [b1]; exact R.shown) (by rw [b2]; exact UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by rw [b2]; have := R.edge.1; omega)
  rw [h6, y57, b3] at q2
  have k {i : UInt16} (hi : i ∈ ([0x705, 0x33, 0x45, 0x700, 0x703, 0x400] : List UInt16)) : r' i = d i := by
    rw [h5.own i (by revert i; decide), ← near (a := i) (by revert i; decide)]
    rcases h4 with rfl | p
    · rfl
    · exact p.1 _ (by revert i; decide)
  have cells : ∀ v, r' 0x57 = v → readX r' = { readX d with v := v } := by
    intro v hv
    simp only [readX, hv, k (i := 0x705) (by decide), k (i := 0x33) (by decide), k (i := 0x45) (by decide), k (i := 0x700) (by decide), k (i := 0x703) (by decide)]
  have wall := w c d ⟨h1, hl, ht, hs, h2, fun i hi => k (by revert i; decide)⟩
  have same : r' 0x57 = d 0x57 → readX r' = readX d := fun h => cells _ h
  have stop : r' 0x57 = 0 → readX r' = still (readX d) := fun h => cells _ h
  have g0 : gait (still (readX d)) = true := (law_still _ gd).1
  refine ⟨?_, _, t, go, ?_⟩
  · unfold Gait
    have : r' 0x57 = d 0x57 ∨ r' 0x57 = 0 := by 
      rcases q2 with ⟨_, k, _⟩ | ⟨_, k, _⟩
      · exact k
      · exact .inr k
    rcases this with k | k
    · rw [same k]; exact gd
    · rw [stop k]; exact g0
  · unfold spotOf
    rw [q1, b2]
    rcases q2 with ⟨k1, k2, _, k3⟩ | ⟨k1, k2, k3⟩
    · rw [k1, k3]
      rcases k2 with k | k
      · exact .inl (by rw [same k])
      · exact .inr (.inl (by rw [stop k]; exact still_owes gd))
    · refine .inr (.inr ?_)
      rw [stop k2]
      have e16 : (r' 0x785).toNat ≤ 16 := by rw [k1]; decide
      have v : (readX d).v = d 0x57 := rfl
      have s0 : 0 ≤ swift (still (readX d)) ∧ swift (still (readX d)) ≤ 255 := (still_owes (X' := 0) (L' := 0) (k' := 0) gd).speed
      rcases wall with wall | wall | ⟨x, m⟩
      · rcases k3 with ⟨_, _, k⟩ | ⟨_, _, k⟩ <;> omega
      · rcases k3 with ⟨_, _, k⟩ | ⟨k', _, k⟩
        · exact .inl (Push.of gd e16 (.inr (by omega)) wall)
        · exact .inl (Push.of gd e16 (.inl ⟨by rw [v]; exact k', k⟩) wall)
      · have way : placeR r' = placeR d - 256 ∨ t ≤ 255 ∧ placeR r' = placeR d + 256 := by
          rcases k3 with ⟨_, _, e⟩ | ⟨_, _, e⟩
          · exact .inl (by omega)
          · exact .inr ⟨back (by rw [← k (i := 0x45) (by decide)]; exact m e), e⟩
        exact block_shove x way s0

/-- **It takes `Slow` one movement further.** -/
theorem slow_frame {C : Course} {P : Int} {m : Nat} (hP : C.wall + 2 ≤ P) (h : SeeCore r r') (g : Hale r) (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) (world : (hc r).L < 0xFF00) (low : 16 ≤ (hc r).L.toNat) (s : Read r)
    (G : Gait r) (u : r 0x723 = 0) (w : ∀ c d, Between r r' c d → Walls C.wall P (placeR d) r') (l : Slow C P m (spotOf r)) : Gait r' ∧ Slow C P (m + 1) (spotOf r') := by
  obtain ⟨G', c, t, go, p⟩ := lag_move h g z0 e8 world low s G u w
  exact ⟨G', l.tick hP go p⟩

#print axioms lag_move
#print axioms slow_frame
end Smb.Level.Surface.Wide
