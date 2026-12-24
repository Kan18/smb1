import Smb.Level.Surface.StrollFlat

/-!
# A frame of the walk to the castle on the clear way, up to the door

`short_frame`: `clear_frame` needs him in front of pixel 3264 at the start of the frame. Here it is enough that by the count he is still in front of pixel 3267 behind his next movement
(`Short`): the tables go to pixel `$CC2`, and no further than that does he get. It also says that who stands on the block stands there still, as long as he is not past pixel `$C6C`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (X readX stepX stopped raw source)
open Smb.Exec.Launch (gainL forwardL)
open Smb.Model.Play (movePlayerHorizontally)

variable {r e s x y z q : Ram}

/-- The speed that his routine gives him. -/
def nextV (r : Ram) : UInt8 := (stepX (readX r) (r 0x1D) 1 (r 0x74E) 0 0 5 1 (r 0x490)).v

/-- **He is in front of pixel 3267, and still is behind his next movement**, and he is not at the screen's left edge. -/
structure Short (r : Ram) : Prop where
  inside : 1 ≤ (hc r).D
  near : pace r < 3267 * 256
  next : pace r + gainL false (nextV r) < 3267 * 256

theorem Short.same (h : Short r) (d : (hc e).D = (hc r).D) (p : pace e = pace r) (v : nextV e = nextV r) : Short e :=
  ⟨by rw [d]; exact h.inside, by rw [p]; exact h.near, by rw [p, v]; exact h.next⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Off the screen's left edge he goes as far as his speed says, and stays off it. -/
theorem march_c (a : HC) (v lock : UInt8) (ok : v ≤ 0x28) (e : edge a = true) (lo : 0xC6B ≤ a.P) (d : a.D < 0xF0) (one : 1 ≤ a.D) (hi : a.P < 0xCC3) :
    let b := Smb.Bound.SpeedPlay.scC (Smb.Bound.SpeedPlay.mvC a v) lock 1
    1 ≤ b.D ∧ q32 b ≤ q32 a + v.toUInt32 * 16 ∧ q32 a < 0x1800000 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, HC.L, HC.P, HC.D, HC.R, Smb.Bound.SpeedLink.pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [Smb.Bound.SpeedPlay.scC, Smb.Bound.SpeedPlay.mvC, movePlayerHorizontally, q32, HC.P, HC.D, HC.L, HC.R, Smb.Bound.SpeedLink.pos16]
  bv_decide

theorem gain_small (v : UInt8) (h : v ≤ 0x28) : gainL false v = v.toNat * 16 := by
  have h := UInt8.le_iff_toNat_le.1 h
  rw [show (0x28 : UInt8).toNat = 40 from rfl] at h
  have : v < 128 := UInt8.lt_iff_toNat_lt.2 (show v.toNat < 128 by omega)
  simp only [gainL, forwardL, this, ite_true]
  split <;> simp; omega

/-- **Behind his routine** he is no further than his speed says. -/
theorem _root_.Smb.Level.Play.Ambling.march {a b : Ram} (h : Ambling a) (pad : a 0x6FC = 1) (dry : a 0x74E ≠ 0) (short : Short a) (seen : (hc a).D < 0xF0) (st : Stepped a b) :
    1 ≤ (hc b).D ∧ pace b ≤ pace a + gainL false (nextV a) ∧ (hc b).P < 0xCC3 := by
  obtain ⟨p1, p2, -, -, v28⟩ := auto_place h pad dry short.near st
  obtain ⟨hale, -⟩ := auto_moved h.engine dry pad h.run h.steer (h.near short.near).2 st (Follow.Still.refl _ _) rfl (.inl rfl)
  obtain ⟨lock, hm⟩ := hc_auto (r := a) st.dry.spring h.engine dry pad
  have hb := (agree_hc (st.agree (steady st.dry h.steer))).trans hm
  have v : speed a = nextV a := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := auto_cells a h.engine dry pad
    have step := Smb.Bound.Opening33.read_raw (source a)
    rw [Stride.source_x, c1, c2, c3, c4, c5, c6, c7, c8, h.run] at step
    exact congrArg X.v step
  have c := march_c (hc a) (speed a) lock v28 h.steer.edge h.far seen short.inside (h.near short.near).1
  simp only at c
  rw [← hb] at c
  obtain ⟨d1, d2, d3⟩ := c
  have g : pace b ≤ pace a + gainL false (nextV a) := by
    rw [← v, gain_small _ v28]
    have k := UInt32.le_iff_toNat_le.1 d2
    have k3 := UInt32.lt_iff_toNat_lt.1 d3
    have s := (speed a).toNat_lt
    simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32, UInt32.reduceToNat] at k k3
    unfold pace; omega
  refine ⟨d1, g, (near_c _ hale.firm.shown p1 (by generalize (hc b).P = u at p2 ⊢; bv_decide) (UInt32.lt_iff_toNat_lt.2 ?_)).1⟩
  exact Nat.lt_of_le_of_lt g short.next

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- `clear_c`, from where he comes to and not from where he starts. -/
theorem short_c (a : HC) (v lock : UInt8) (ok : v ≤ 0x28) (e : edge a = true) (s : shown a = true) (lo : 0xC6B ≤ a.P) (d : a.D < 0xF0) (left : 0xB80 ≤ a.L) (hi : a.P < 0xCC3)
    (beside : a.P = 0xC6D → 1 ≤ v) (after : (Smb.Bound.SpeedPlay.scC (Smb.Bound.SpeedPlay.mvC a v) lock 1).P < 0xCC3) :
    let b := Smb.Bound.SpeedPlay.scC (Smb.Bound.SpeedPlay.mvC a v) lock 1
    a.P ≤ b.P ∧ b.P ≤ 0xCC2 ∧ a.L ≤ b.L ∧ b.L - a.L ≤ b.P - a.P ∧ b.D < 0xF0 ∧ (b.P = 0xC6D → 1 ≤ b.spd) ∧ (b.spd = v ∨ b.spd = 0) := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, shown, HC.L, HC.P, HC.D, HC.R, Smb.Bound.SpeedLink.pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [Smb.Bound.SpeedPlay.scC, Smb.Bound.SpeedPlay.mvC, movePlayerHorizontally, HC.P, HC.L, HC.R, Smb.Bound.SpeedLink.pos16] at *
  bv_decide

section
attribute [local irreducible] last clearSky clearMap way loaderCells

set_option maxRecDepth 20000 in
/-- **Behind his movement.** On the floor he does not rise. -/
theorem Clear.moves_short (h : Clear q) (pad : q 0x6FC = 1) (dry : q 0x74E ≠ 0) (short : Short q) (st : Stepped q y) : Landing q y ∧ (q 0xCE = floorAt q → floorAt q ≤ y 0xCE) ∧ 1 ≤ (hc y).D ∧ pace y ≤ pace q + gainL false (nextV q) := by
  have hi := (h.amb.near short.near).1
  have ag := st.agree (steady st.dry h.amb.steer)
  obtain ⟨lock, hm⟩ := hc_auto (r := q) st.dry.spring h.amb.engine dry pad
  have hb := (agree_hc ag).trans hm
  obtain ⟨p1, p2, p3, p4, v28⟩ := auto_place h.amb pad dry short.near st
  obtain ⟨m1, m2⟩ := pixel_of (r := q) h.amb.far (by clear hb hm; generalize (hc q).P = u at *; bv_decide)
  obtain ⟨n1, n2⟩ := pixel_of p1 p2
  -- his speed
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := auto_cells q h.amb.engine dry pad
  have step := Smb.Bound.Opening33.read_raw (source q)
  rw [Stride.source_x, c1, c2, c3, c4, c5, c6, c7, c8, h.amb.run] at step
  have go : (hc q).P = 0xC6D → 1 ≤ speed q := fun t => by
    have t' : q 0x86 = 0x6D := by
      have t := congrArg UInt16.toNat t
      rw [← m2] at t
      refine UInt8.toNat_inj.1 ?_
      show _ = 0x6D
      have : (0xC6D : UInt16).toNat = 0xC6D := rfl
      omega
    obtain ⟨b1, b2⟩ := h.beside t'
    have := onward_goes (readX q) (q 0x1D) (q 0x490) (q 0x74E) h.amb.free h.amb.onward b1 b2
    rw [← step] at this; exact this
  obtain ⟨m3, m4, after⟩ := h.amb.march pad dry short h.seen st
  rw [hb] at after
  have c := short_c (hc q) (speed q) lock v28 h.amb.steer.edge h.amb.steer.shown h.amb.far h.seen h.left hi go after
  simp only at c
  rw [← hb] at c
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := c
  have d1' := UInt16.le_iff_toNat_le.1 d1
  have d2' := UInt16.le_iff_toNat_le.1 d2
  have t2 : (0xCC2 : UInt16).toNat = 0xCC2 := rfl
  have p1' := UInt16.le_iff_toNat_le.1 p1
  have t1 : (0xC6B : UInt16).toNat = 0xC6B := rfl
  have q1' := UInt16.le_iff_toNat_le.1 h.amb.far
  have beside : y 0x86 = 0x6D → 1 ≤ y 0x57 ∧ y 0x45 = 1 := fun t => by
    have a : 1 ≤ (hc y).spd := d6 (UInt16.toNat_inj.1 (by rw [← n2, t]; rfl))
    have a' : 1 ≤ speed q := by
      rcases d7 with d7 | d7
      · rw [← d7]; exact a
      · rw [d7] at a; exact absurd a (by decide)
    refine ⟨a, ?_⟩
    have e45 : y 0x45 = (readX (moveRam q)).md := ag 0x45 (by decide)
    rw [e45, x_move]
    exact stopped_on _ _ a' v28
  -- his height
  obtain ⟨f1, f2, f3, f4⟩ := auto_sink h.amb.engine dry pad h.one (by
    have := h.low; unfold floorAt at this; split at this <;> (revert this; generalize q 0xCE = u; intro this; bv_decide)) h.fall h.state
  have a1 := ag 0xB5 (by decide); have a2 := ag 0x9F (by decide); have a3 := ag 0x433 (by decide); have a4 := ag 0x70A (by decide)
  have a5 := ag 0x1D (by decide); have a6 := ag 0xCE (by decide)
  rw [← a1] at f1; rw [← a2, ← a3, ← a4] at f2; rw [← a5] at f3; rw [← a6, ← a2] at f4
  have deep : y 0xCE ≤ floorAt q + 4 := by
    have l := h.low; have re := h.rest; have g4 := (gentle_rest h.fall).2
    have fl : floorAt q = 0xA0 ∨ floorAt q = 0xB0 := by unfold floorAt; split <;> simp
    revert l re g4 fl f4
    generalize floorAt q = F; generalize q 0xCE = c; generalize q 0x9F = w; generalize y 0xCE = c'; generalize y 0x9F = w'; generalize q 0x1D = t
    intro f4 l re g4 fl
    rcases f4 with ⟨_, rfl, _⟩ | rfl | rfl
    · bv_decide
    · by_cases E : c = F
      · rw [re E, E]; bv_decide
      · bv_decide
    · by_cases E : c = F
      · rw [re E, E]; bv_decide
      · bv_decide
  have onto : ∀ u : UInt8, 0x6B ≤ u.toNat → u.toNat ≤ 0xC2 → u ∈ onBlock ∨ u = 0x6D ∨ u ∈ beyond := by
    have all : ∀ i : Fin 256, 0x6B ≤ i.val → i.val ≤ 0xC2 → UInt8.ofNat i.val ∈ onBlock ∨ UInt8.ofNat i.val = 0x6D ∨ UInt8.ofNat i.val ∈ beyond := by native_decide
    intro u h1 h2
    have := all ⟨u.toNat, u.toNat_lt⟩ h1 h2
    simpa only [UInt8.ofNat_toNat] using this
  have wide : y 0xCE ≤ 0xB4 := by
    revert deep; unfold floorAt; split <;> (generalize y 0xCE = u; intro deep; bv_decide)
  have sky : Known clearSky y := fun d hd => by
    have := sky_moves d.1 (List.mem_map.2 ⟨d, hd, rfl⟩)
    rw [st.same _ this.1 this.2]; exact h.sky d hd
  -- the scroll goes no further than he
  obtain ⟨u, hu, u73, usc⟩ := move_both st.dry.spring h.amb.steer.speed h.amb.steer.edge
  have old {a : UInt16} (ha : a ∈ sceneCells) (n : a ≠ 0x73D) : y a = q a := st.same a (scene_moves a ha n).1 (scene_moves a ha n).2
  obtain ⟨k1, k2, k3⟩ := scene_due
  have hu := UInt8.le_iff_toNat_le.1 hu
  simp only [UInt8.reduceToNat] at hu
  have s1 : Scroll.screen y = (hc q).L.toNat + u.toNat := by
    have e1 : Scroll.screen y = Scroll.screen (moveRam q) := by unfold Scroll.screen; rw [ag 0x71A (by decide), ag 0x71C (by decide)]
    have l := UInt16.lt_iff_toNat_lt.1 (h.amb.near short.near).2
    have : (0xFF00 : UInt16).toNat = 0xFF00 := rfl
    rw [e1, usc, screen_left, Nat.mod_eq_of_lt (by omega)]
  have s2 : u.toNat ≤ (hc y).P.toNat - (hc q).P.toNat := by
    have a := UInt16.le_iff_toNat_le.1 d4
    rw [UInt16.toNat_sub_of_le _ _ d3, UInt16.toNat_sub_of_le _ _ d1, ← screen_left y, s1] at a
    omega
  have wy : World y := by
    refine ⟨fun d hd => ?_, fun d hd => ?_, by omega, ?_⟩
    · have i := k3 d hd
      rw [old i.1 i.2]; exact h.world.idle d hd
    · rw [old (way_in (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩))) (k2 d hd)]; exact h.world.way d hd
    · refine h.world.count.2.scrolled (u := u.toNat) (fun a ha => old (loader_in ha) (k1 a ha)) ?_ (by omega) (by omega)
      have := h.world.due
      rw [ag 0x73D (by decide), u73, UInt8.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have map : Known clearMap y := fun d hd => by
    have hd : d ∈ way ++ clearSky := by unfold clearMap at hd; exact hd
    exact (List.mem_append.1 hd).elim (wy.way d) (sky d)
  have y57 : y 0x57 ≤ 0x28 := by
    have : (hc y).spd ≤ 0x28 := by
      rcases d7 with d7 | d7 <;> rw [d7]
      · exact v28
      · decide
    exact this
  have stays : q 0xCE = floorAt q → floorAt q ≤ y 0xCE := fun E => by
    have re := h.rest E
    have fl : floorAt q = 0xA0 ∨ floorAt q = 0xB0 := by unfold floorAt; split <;> simp
    rw [re, E] at f4
    revert f4 fl; generalize floorAt q = F; generalize y 0xCE = c'; generalize y 0x9F = w'; intro f4 fl; bv_decide
  refine ⟨⟨⟨n1, f1, by rw [f3]; exact h.state, (gentle_rest f2).2, y57, ?_, map⟩, wy, sky, d5, ?_, f2, beside⟩, stays, m3, m4⟩
  · rcases onto (y 0x86) (by omega) (by omega) with o | o | o
    · refine .inl ⟨o, ?_⟩
      have : ∀ u ∈ onBlock, u.toNat < 0x6D := by unfold onBlock; decide
      have o := this _ o
      have : floorAt q = 0xA0 := ite_eq_left (UInt8.lt_iff_toNat_lt.2 (show _ < 0x6D by omega))
      rw [this] at deep; exact deep
    · refine .inr (.inl ⟨o, (beside o).1, wide⟩)
    · exact .inr (.inr ⟨o, wide⟩)
  · exact UInt16.le_trans h.left d3

/-- In front of the collision. -/
theorem Clear.lands_short (h : Clear r) (short : Short r) (dry : r 0x74E ≠ 0) (down : FreeDown clearHead r x) (auto : Autoed x y) :
    ∃ q, (∀ i, i ≠ 0x1ED → i ≠ 0x1EE → q i = x i) ∧ (∀ {a : UInt16}, a ∈ clearOwn → q a = r a) ∧ Landing q y ∧ (q 0xCE = floorAt q → floorAt q ≤ y 0xCE) ∧ 1 ≤ (hc y).D ∧ pace y ≤ pace r + gainL false (nextV r) := by
  have down' : FreeDown strollHead r x := ⟨down.tick, down.side, fun a ha => down.same a (stroll_cells.1 a ha)⟩
  obtain ⟨q, qx, stp, old, clock, xq, paceq, sq, hq, pad, dq, nq⟩ := start down' auto h.amb short.near dry
  have k {a : UInt16} (ha : a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt) : q a = r a := by
    obtain ⟨c1, _, c3, c4, c5, c6⟩ := clear_cells ha
    exact (qx a c5 c6).trans (down.same a c1 c3 c4)
  have cq := h.same hq (fun a ha => k (.inl ha)) (fun a ha => k (.inr (.inl ha))) fun a ha => k (.inr (.inr ha))
  have nv : nextV q = nextV r := by unfold nextV; rw [xq, k (a := 0x1D) (.inl (by decide)), old (a := 0x74E) (by decide) (by decide), old (a := 0x490) (by decide) (by decide)]
  have m := cq.moves_short pad dq (short.same (same_place fun a ha => k (.inl (by revert ha; revert a; decide))).2.2 paceq nv) stp
  rw [paceq, nv] at m
  exact ⟨q, qx, fun ha => k (.inl ha), m⟩

/-- Behind his movement he is in one of the three bands. -/
theorem Clear.band_short (h : Clear r) (short : Short r) (dry : r 0x74E ≠ 0) (down : FreeDown clearHead r x) (auto : Autoed x y) :
    ∃ l ∈ clearBands, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  obtain ⟨_, _, _, l, _⟩ := h.lands_short short dry down auto
  have down' : FreeDown strollHead r x := ⟨down.tick, down.side, fun a ha => down.same a (stroll_cells.1 a ha)⟩
  obtain ⟨q, qx, stp, old, clock, xq, paceq, sq, hq, pad, dq, nq⟩ := start down' auto h.amb short.near dry
  obtain ⟨a1, a2, a3⟩ := auto_pads hq.engine dq pad
  have ag := stp.agree (steady stp.dry sq)
  have b1 : y 0x0A = 0 := (ag _ (by decide)).trans a1
  have b2 : y 0x0B = 0 := (ag _ (by decide)).trans a2
  have b3 : y 0x0C = 1 := (ag _ (by decide)).trans a3
  have b4 : odds.mem (y 0x490) = true := odds_mem (by rw [stp.same _ (by decide) (by decide), old (by decide) (by decide)]; exact h.amb.free)
  have b5 : (VS.set [0, 1, 2]).mem (y 0x1D) = true := by rcases l.feet.state with k | k <;> rw [k] <;> decide
  have at_ (p : List UInt8) (hp : y 0x86 ∈ p) : ∀ d ∈ clearAt p, d.2.mem (y d.1) = true := by
    have e : clearAt p = [(0x490, odds), (0x0A, .set [0]), (0x0B, .set [0]), (0x0C, .set [1]), (0x1D, .set [0, 1, 2]), (0x6D, .set [0x0C]), (0x86, .set p)] := by
      simp [clearAt, reachAt]
    intro d hd
    rw [e] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact b4
    · exact one_mem b1
    · exact one_mem b2
    · exact one_mem b3
    · exact b5
    · exact one_mem l.feet.page
    · simpa [VS.mem] using hp
  rcases l.feet.spot with k | k | k
  · exact ⟨_, List.mem_cons_self .., at_ _ k.1⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), at_ _ (by simp [k.1])⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), at_ _ k.1⟩

/-- The first half. The last part: from the floor he comes to stand on the block, if he is not past it. -/
theorem Clear.goes_short (h : Clear r) (short : Short r) (dry : r 0x74E ≠ 0) (t : Trip false true clearHead (effs2 clearHeadJs) r s) : Flat r s ∧ (r 0xCE = floorAt r → s 0x86 < 0x6D → s 0x1D = 0 ∧ s 0xCE = 0xA0) ∧ 1 ≤ (hc s).D ∧ pace s ≤ pace r + gainL false (nextV r) := by
  obtain ⟨a, b, s1, k, t⟩ := t.must
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s2, down, t⟩
  · cases t.1
  · cases t.2.1
  obtain ⟨x, y, s3, auto, t⟩ := t.must
  obtain ⟨p, z, s4, feet, t⟩ := t.must
  have down' := FreeDown.of clear_watches (s1.trans s2) down s3
  obtain ⟨q, qx, old, l, up, in_, far⟩ := h.lands_short short dry down' auto
  refine ⟨⟨q, x, y, p, z, qx, down', auto, l.same (fun a ha => s4.1 a (clear_cells ha).2.1) sky_in, s4, feet, t.2⟩, fun E px => ?_, ?_⟩
  rotate_left
  · have g {a : UInt16} (ha : a ∈ ([0x6D, 0x86, 0x71A, 0x71C, 0x400] : List UInt16)) : s a = y a := by
      have c : (([0x6D, 0x86, 0x71A, 0x71C, 0x400] : List UInt16).all fun a => clearPast.held.contains a && decide (a < 0x800) && !inRanges footRanges a) = true := by native_decide
      have c := List.all_eq_true.1 c a ha
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true'] at c
      exact (t.2.1 a c.1.1).trans ((feet.same a c.1.2 c.2).trans (s4.1 a c.1.1))
    rw [(same_place fun a ha => g (by revert ha; revert a; decide)).2.2, same_pace fun a ha => g ha]
    exact ⟨in_, far⟩
  have s5 : clearPast.Still z s := t.2
  have g {a : UInt16} (ha : a ∈ clearOwn) : s a = z a := s5.1 a (clear_cells (.inl ha)).2.1
  have g4 {a : UInt16} (ha : a ∈ clearOwn) : p a = y a := s4.1 a (clear_cells (.inl ha)).2.1
  have fq : floorAt q = floorAt r := floor_same (old (by decide))
  have up := up (by rw [old (by decide), fq]; exact E)
  have p86 : p 0x86 = s 0x86 := ((g (by decide)).trans (feet.same _ (by decide) (by decide))).symm
  have fp : floorAt p = 0xA0 := by unfold floorAt; rw [p86]; exact ite_eq_left px
  have hq : 0xA0 ≤ p 0xCE := by
    rw [g4 (by decide)]
    refine UInt8.le_trans ?_ up
    unfold floorAt; split <;> decide
  rw [g (a := 0x1D) (by decide), g (a := 0xCE) (by decide)]
  rcases feet.lands with ⟨_, _, _, _, lt⟩ | ⟨a, b, _⟩
  · rw [fp] at lt; exact absurd lt (UInt8.not_lt.2 hq)
  · exact ⟨a, b.trans fp⟩

/-- The step without a push, from one with a push and what is known of his place. -/
theorem unpushed (s : Stroll true 0 (stroller 0 r) (stroller 0 e)) (n3 : r 0x1D ≠ 3) (dry : r 0x74E ≠ 0) (free : r 0x490 &&& 1 = 1) (run : e 0x783 = 0)
    (p : pace e ≤ pace r + gainL false (nextV r)) : Stroll false 0 (stroller 0 r) (stroller 0 e) := by
  generalize hc' : stroller 0 e = c' at s ⊢
  cases s with
  | paused => exact .paused _
  | hangs a => exact absurd a n3
  | over a => exact absurd a n3
  | off a => exact absurd a n3
  | walks s1 s2 sure sure' t ha hc hy hv hx hp =>
    subst hc'
    refine .walks s1 s2 sure sure' t ha hc hy hv hx ?_
    rename_i side coll area y
    have hy : y = stepX (readX r) (r 0x1D) 1 area 0 0 5 1 coll := by
      have r0 : (stroller 0 e).run = 0 := run
      rw [r0] at hy; exact hy
    have v : y.v = nextV r := by
      rw [hy]
      have c := congrArg X.v ((auto_cls (readX r) (r 0x1D) coll area hc ha).trans (auto_cls (readX r) (r 0x1D) (r 0x490) (r 0x74E) free dry).symm)
      exact c
    rw [v]; exact p

/-- **What a frame does.** `moved`: nothing pushes him, and from the floor he comes to stand on the block, if he is not past it. -/
inductive Marched (r e : Ram) : Prop
  | paused : (∀ a ∈ strollTail.held, e a = r a) → e 0xCE = r 0xCE → Clear e → Marched r e
  | moved : MasterTick r e → Stroll false 0 (stroller 0 r) (stroller 0 e) → Clear e → 1 ≤ (hc e).D →
      (r 0xCE = floorAt r → e 0x86 < 0x6D → e 0x1D = 0 ∧ e 0xCE = 0xA0) → Marched r e

/-- **One frame of the walk on the clear way, up to the door.** -/
theorem short_frame {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (auto : c.p.ram 0x70B = 0) (h : Clear c.p.ram)
    (short : Short c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ r 0x759 = c.p.ram 0x759 ∧ r 0x70B = 0 ∧ Marched c.p.ram r) c' := by
  have dry := Halt.last_dry _ he.ram.mem
  have needs : Needs2 clearHead clearHeadJs c.p.ram := by
    refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
    have e : b = a := e
    subst e
    refine ⟨fun e => (by cases e), fun p s' => ⟨trivial, fun d down => ?_⟩⟩
    refine ⟨fun e => (by cases e), fun x s3 => ⟨⟨trivial, fun y _ w => h.band_short short dry (.of clear_watches (s.trans s') down s3) w⟩, fun y w => ⟨fun e => (by cases e), fun p s4 => ⟨?_, fun _ _ => trivial⟩⟩⟩⟩
    · obtain ⟨q, _, _, l, _⟩ := h.lands_short short dry (.of clear_watches (s.trans s') down s3) w
      exact (l.same (fun a ha => s4.1 a (clear_cells ha).2.1) sky_in).feet
  have x := clear_kinds.route he (fun d hd => ?_) needs fun s _ _ t => ?_
  rotate_left
  · rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · simp only [stStroll, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | hd | rfl | rfl
        · exact one_mem h.amb.engine
        · exact coins d hd
        · exact one_mem auto
        · exact one_mem h.amb.task
      · exact h.world.idle d hd
    · have hd : d ∈ way ++ clearSky := by unfold clearMap at hd; exact hd
      exact (List.mem_append.1 hd).elim (h.world.way d) (h.sky d)
  · obtain ⟨w, _⟩ := (h.goes_short short dry t).1.world
    refine ⟨fun e => (by cases e), fun a st => ⟨?_, fun _ _ => trivial⟩⟩
    exact w.count.keep (fun a ha => st.1 a (clear_kept.2.2 _ (List.mem_append_left _ (List.mem_append_right _ ha)))) (st.1 _ (clear_kept.2.2 _ (by simp [wayHeld])))
      (st.1 _ (clear_kept.1 _ (by decide)).1)
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  refine ⟨n1, { e with ram := ⟨e.ram.1, ?_⟩ }⟩
  rcases e.ram.2 with t | ⟨s1, k, t, t'⟩
  · have st := (clear_halt t).1
    have old {a : UInt16} (ha : a ∈ strollHead.held) := st a (stroll_cells.1 a ha)
    have own {a : UInt16} (ha : a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt) := st a (clear_cells ha).1
    exact ⟨old (by decide), (old (by decide)).trans auto, .paused (fun a ha => old (by revert ha; revert a; decide)) (own (a := 0xCE) (.inl (by decide)))
      (h.same (h.amb.same fun a ha => old ha) (fun a ha => own (.inl ha)) (fun a ha => own (.inr (.inl ha))) fun a ha => own (.inr (.inr ha)))⟩
  · obtain ⟨f, ground, in_, far⟩ := h.goes_short short dry t
    obtain ⟨w, m⟩ := f.world
    obtain ⟨held, we, me⟩ := clear_keeps w m t'
    have d := (f.went.tail fun a ha => held a (.inr (by revert ha; revert a; decide))).done h.amb short.near dry
    obtain ⟨q, x, y, p, z, qx, down, au, l, _, feet, st⟩ := f
    have g {a : UInt16} (ha : a ∈ ([0x0E, 0x490] : List UInt16)) : c'.p.ram a = z a := by
      have : (([0x0E, 0x490] : List UInt16).all fun a => clearPast.held.contains a && strollTail.held.contains a) = true := by native_decide
      have := List.all_eq_true.1 this a ha
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
      exact (held a (.inr this.2)).trans (st.1 a this.1)
    have free : c'.p.ram 0x490 &&& 1 = 1 := by rw [g (by decide)]; exact feet.free
    obtain ⟨p1, p2, p3⟩ := d.place free
    have amb : Ambling c'.p.ram := ⟨(g (by decide)).trans feet.engine, d.steer, (held _ (.inr (by decide))).trans (clear_knows k), free, d.run, d.onward, p1, p2, p3⟩
    have o {a : UInt16} (ha : a ∈ clearOwn) := held a (.inl ha)
    have cl := l.clear feet amb (fun a ha => (o ha).trans (st.1 a (clear_cells (.inl ha)).2.1)) we me
    have pl := same_place (e := c'.p.ram) (r := s1) fun a ha => o (by revert ha; revert a; decide)
    have pa : pace c'.p.ram = pace s1 := same_pace fun a ha => by
      by_cases n : a = 0x400
      · rw [n]; exact held _ (.inr (by decide))
      · exact o (by revert ha n; revert a; decide)
    refine ⟨d.time, d.joy.trans auto, .moved d.tick (unpushed d.stroll ?_ dry h.amb.free d.run (by rw [pa]; exact far)) cl (by rw [pl.2.2]; exact in_) fun E px => ?_⟩
    · rcases h.state with k | k <;> rw [k] <;> decide
    · rw [o (a := 0x1D) (by decide), o (a := 0xCE) (by decide)]
      exact ground E (by rw [← o (a := 0x86) (by decide)]; exact px)
end

#print axioms short_frame
end Smb.Level.Surface.Home
