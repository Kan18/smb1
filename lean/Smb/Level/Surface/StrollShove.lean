import Smb.Level.Surface.StrollShoveCuts
import Smb.Level.Surface.StrollNear

/-!
# A frame of the clear way to the castle, where the pole's block may push him

`shove_frame`: as `short_frame`, for any left edge of the screen with which he comes off the pole at pixel `$C6B`, that is from `$B7C` on. With the edge at `$B7E` the screen holds him
at rest on pixel `$C6D`, the block pushes him to `$C6E`, and so on; `Shoved` allows that. The loader's count goes by the scroll (`Loads 647 t`), since he may go back a pixel. What the
frame does to his speed and his place is `stroll_any`; the tables say here that neither a wall nor the bottom of the screen comes in.

The numbers of this level: `$C6B`, `$C6D`, `$C6E` are his pixels at the pole's block, `$CC2` the last one with no castle in his reach.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (X readX stepX stopped raw source)
open Smb.Exec.Launch (gainL forwardL)
open Smb.Model.Play (movePlayerHorizontally xPhysics animSpeed imposeFriction tbl3)

variable {r e s x y z q p : Ram}

/-! ## What stays around him -/

/-- The blocks at rest and the map. -/
structure Around (r : Ram) : Prop where
  idle : Known idle r
  way : Known way r
  sky : Known clearSky r

theorem Around.map (h : Around r) : Known clearMap r := fun d hd => by
  have hd : d ∈ Home.way ++ clearSky := by unfold clearMap at hd; exact hd
  exact (List.mem_append.1 hd).elim (h.way d) (h.sky d)
theorem Around.same (h : Around r) (k : ∀ a, a ∈ sceneCells ∨ a ∈ skyAt → e a = r a) : Around e :=
  ⟨idle_keep h.idle fun a ha => k a (.inl ha), way_same h.way fun a ha => k a (.inl (way_in ha)), fun d hd => by rw [k _ (.inr (sky_in d hd))]; exact h.sky d hd⟩

/-- **On the way to the castle**, above the floor or on it; beside the block he may stand still, and he may be a pixel past the screen's edge there. -/
structure Shoved (r : Ram) : Prop where
  amb : Ambling r
  inside : 1 ≤ (hc r).D
  wide : (hc r).D ≤ 0xF0
  seen : (hc r).D < 0xF0 ∨ ((hc r).P = 0xC6E ∧ r 0x57 = 0)
  around : Around r
  /-- The scroll since the pole, for the loader. -/
  load : ∃ t, Loads 647 t r ∧ 0xC6B + t ≤ (hc r).P.toNat ∧ ((hc r).D = 0xF0 → t ≤ 2)
  one : r 0xB5 = 1
  state : r 0x1D = 0 ∨ r 0x1D = 2
  fall : gentle (r 0x9F) (r 0x433) (r 0x70A) = true
  low : r 0xCE ≤ floorAt r
  rest : r 0xCE = floorAt r → r 0x9F = 0

theorem Shoved.same (h : Shoved r) (amb : Ambling e) (k : ∀ a, a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt → e a = r a) (near : (hc r).P < 0xCC3) : Shoved e := by
  have o {a : UInt16} (ha : a ∈ clearOwn) := k a (.inl ha)
  have p := same_place (e := e) (r := r) fun a ha => o (by revert ha; revert a; decide)
  have f := floor_same (e := e) (r := r) (o (by decide))
  obtain ⟨t, l, l1, l2⟩ := h.load
  have near := UInt16.lt_iff_toNat_lt.1 near
  have n3 : (0xCC3 : UInt16).toNat = 0xCC3 := rfl
  refine ⟨amb, by rw [p.2.2]; exact h.inside, by rw [p.2.2]; exact h.wide, by rw [p.2.2, p.1, o (a := 0x57) (by decide)]; exact h.seen, h.around.same fun a ha => k a (.inr ha),
    ⟨t, l.same (fun a ha => k a (.inr (.inl (loader_in ha)))) (k _ (.inr (.inl due_in))) (by omega), by rw [p.1]; exact l1, by rw [p.2.2]; exact l2⟩,
    (o (by decide)).trans h.one, by rw [o (by decide)]; exact h.state, by rw [o (by decide), o (by decide), o (by decide)]; exact h.fall, by rw [o (by decide), f]; exact h.low, fun t => ?_⟩
  rw [o (a := 0xCE) (by decide), f] at t; rw [o (by decide)]; exact h.rest t

/-! ## The collision -/

/-- Behind his movement. -/
structure Ready (y : Ram) : Prop where
  page : y 0x6D = 0x0C
  one : y 0xB5 = 1
  state : y 0x1D = 0 ∨ y 0x1D = 2
  fall : y 0x9F ≤ 4
  pace : y 0x57 ≤ 0x28
  spot : (y 0x86 ∈ onBlock ∧ y 0xCE ≤ 0xA4) ∨ (y 0x86 = 0x6D ∧ y 0xCE ≤ 0xB4) ∨ (y 0x86 ∈ beyond ∧ y 0xCE ≤ 0xB4)
  map : Known clearMap y

/-- **What the collision does**: as `FeetStep`, or a push by a pixel besides. -/
structure ShoveStep (r r' : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges shoveRanges a = false → r' a = r a
  engine : r' 0x0E = 5
  free : r' 0x490 &&& 1 = 1
  one : r' 0xB5 = 1
  lands : (r' 0x1D = 2 ∧ r' 0xCE = r 0xCE ∧ r' 0x9F = r 0x9F ∧ r' 0x433 = r 0x433 ∧ r 0xCE < floorAt r) ∨
    (r' 0x1D = 0 ∧ r' 0xCE = floorAt r ∧ r' 0x9F = 0 ∧ r' 0x433 = 0)
  place : (r' 0x86 = r 0x86 ∧ r' 0x57 = r 0x57 ∨ r 0x86 = 0x6D ∧ r' 0x86 = 0x6E ∧ r' 0x57 = 0) ∧ r' 0x6D = r 0x6D

theorem shove_wide {a : UInt16} (h : inRanges shoveRanges a = false) : inRanges footRanges a = false := by
  simp only [shoveRanges, inRanges, List.any_append, Bool.or_eq_false_iff] at h
  exact h.2
theorem shove_air_wide {a : UInt16} (h : inRanges shoveRanges a = false) : inRanges shoveAirRanges a = false := by
  have f := stay_wide (shove_wide h)
  simp only [shoveRanges, shoveAirRanges, inRanges, List.any_append, Bool.or_eq_false_iff] at h f ⊢
  exact ⟨h.1, f⟩

theorem FeetStep.shoved (h : FeetStep r e) : ShoveStep r e :=
  ⟨fun a l n => h.same a l (shove_wide n), h.engine, h.free, h.one, h.lands, .inl ⟨h.same _ (by decide) (by decide), h.same _ (by decide) (by decide)⟩, h.same _ (by decide) (by decide)⟩

section
attribute [local irreducible] last clearMap

theorem shove_pre {ys : List UInt8} (h : Ready r) (m : last.Mem r) (auto : Known (autoCells 5 1) r) (h1 : r 0x86 = 0x6D) (h2 : r 0x57 = 0) (h4 : r 0xCE ∈ ys) :
    ∀ d ∈ shovePre ys, d.2.mem (r d.1) = true := by
  obtain ⟨g1, g2, g3, -⟩ := glob0 m
  obtain ⟨z1, z2, z3⟩ := last_size m
  refine fit_setAll fun d hd => ?_
  rcases List.mem_append.1 hd with hd | hd
  · rcases List.mem_append.1 hd with hd | hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show (VS.set [0, 2]).mem (r 0x1D) = true
        rcases h.state with e | e <;> rw [e] <;> decide
      · exact one_mem h.page
      · exact one_mem h1
      · exact one_mem h2
      · simpa [VS.mem] using h4
      · exact one_mem h.one
      · exact ups_fit (Nat.zero_le _) (UInt8.le_iff_toNat_le.1 h.fall)
      · exact one_mem z3
      · exact z1
      · exact z2
      · exact one_mem g1
      · exact one_mem g2
      · exact one_mem g3
    · exact h.map d hd
  · exact auto d hd
end

section
attribute [local irreducible] last clearMap shovePre ups

theorem shove_run {c : Plan.Core} (h : At 0xB15A 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram) (auto : Known (autoCells 5 1) c.p.ram) (f : Ready c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 shoveRanges c.p.ram c' ∧ ShoveStep c.p.ram c'.p.ram := by
  by_cases w : c.p.ram 0x86 = 0x6D ∧ c.p.ram 0x57 = 0
  rotate_left
  · have on : OnFeet c.p.ram := by
      refine ⟨f.page, f.one, f.state, f.fall, f.pace, ?_, f.map⟩
      rcases f.spot with a | ⟨a, b⟩ | a
      · exact .inl a
      · refine .inr (.inl ⟨a, ?_, b⟩)
        have : c.p.ram 0x57 ≠ 0 := fun z => w ⟨a, z⟩
        revert this; generalize c.p.ram 0x57 = u; intro this; bv_decide
      · exact .inr (.inr a)
    refine (feet_run h fl m auto on).mono fun c' ⟨a, s⟩ => ?_
    exact ⟨⟨a.here, a.flags, a.mem, fun i l n => a.same i l (shove_wide n)⟩, s.shoved⟩
  obtain ⟨px, v0⟩ := w
  have fa : floorAt c.p.ram = 0xB0 := by unfold floorAt; rw [px]; decide
  have low : (c.p.ram 0xCE).toNat ≤ 0xB4 := by
    have k : c.p.ram 0xCE ≤ 0xB4 := by
      rcases f.spot with a | a | a
      · exact UInt8.le_trans a.2 (by decide)
      · exact a.2
      · exact a.2
    exact UInt8.le_iff_toNat_le.1 k
  have place {c' : Plan.Core} {l : Cells} (p : Known (l ++ shovedAt) c'.p.ram) :
      (c'.p.ram 0x86 = c.p.ram 0x86 ∧ c'.p.ram 0x57 = c.p.ram 0x57 ∨ c.p.ram 0x86 = 0x6D ∧ c'.p.ram 0x86 = 0x6E ∧ c'.p.ram 0x57 = 0) ∧ c'.p.ram 0x6D = c.p.ram 0x6D := by
    have p : Known shovedAt c'.p.ram := fun d hd => p d (List.mem_append_right _ hd)
    have q := p (0x86, .set [besideBlock, pastBlock]) (by simp [shovedAt])
    have v : c'.p.ram 0x57 = 0 := one_of p (by simp [shovedAt])
    refine ⟨?_, (one_of p (a := 0x6D) (v := 0x0C) (by simp [shovedAt])).trans f.page.symm⟩
    have q : c'.p.ram 0x86 = 0x6D ∨ c'.p.ram 0x86 = 0x6E := by simpa [VS.mem, besideBlock, pastBlock] using q
    rcases q with q | q
    · exact .inl ⟨q.trans px.symm, v.trans v0.symm⟩
    · exact .inr ⟨px, q, v⟩
  have air {ys : List UInt8} (mem : (shovePre ys, openAir ++ shovedAt) ∈ shoveAirCases) (h4 : c.p.ram 0xCE ∈ ys) (lt : c.p.ram 0xCE < floorAt c.p.ram) :
      Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 shoveRanges c.p.ram c' ∧ ShoveStep c.p.ram c'.p.ram := by
    refine (Area.cases shove_air mem h fl (shove_pre f m auto px v0 h4) m).mono fun c' ⟨a, p⟩ => ?_
    have p : Known (openAir ++ shovedAt) c'.p.ram := p
    have s {i : UInt16} (l : i < 0x800) (n : inRanges shoveAirRanges i = false) := a.same i l n
    exact ⟨⟨a.here, a.flags, a.mem, fun i l n => a.same i l (shove_air_wide n)⟩, fun i l n => a.same i l (shove_air_wide n), one_of p (by simp [openAir]),
      odd_of (p (0x490, odds) (by simp [openAir])), (s (by decide) (by decide)).trans f.one,
      .inl ⟨one_of p (by simp [openAir]), s (by decide) (by decide), s (by decide) (by decide), s (by decide) (by decide), lt⟩, place p⟩
  by_cases a : (c.p.ram 0xCE).toNat < 0xB0
  · have lt : c.p.ram 0xCE < floorAt c.p.ram := by rw [fa]; exact UInt8.lt_iff_toNat_lt.2 a
    by_cases b : (c.p.ram 0xCE).toNat ≤ 0x7F
    · exact air (by simp [shoveAirCases]) (ups_mem (Nat.zero_le _) b) lt
    · exact air (by simp [shoveAirCases]) (ups_mem (by omega) (by omega) : c.p.ram 0xCE ∈ ups 0x80 0xAF) lt
  · refine (Area.cases shove_ground (q := (shovePre (ups 0xB0 0xB4), stoodAt 0xB0 ++ shovedAt)) (by simp [shoveGroundCases]) h fl
      (shove_pre f m auto px v0 (ups_mem (by omega) low)) m).mono fun c' ⟨a, p⟩ => ?_
    have p : Known (stoodAt 0xB0 ++ shovedAt) c'.p.ram := p
    exact ⟨a, a.same, one_of p (by simp [stoodAt]), odd_of (p (0x490, odds) (by simp [stoodAt])), one_of p (by simp [stoodAt]),
      .inr ⟨one_of p (by simp [stoodAt]), by rw [fa]; exact one_of p (by simp [stoodAt]), one_of p (by simp [stoodAt]), one_of p (by simp [stoodAt])⟩, place p⟩
end

section
attribute [local irreducible] last clearMap

/-- **The collision on the clear way**, with the push. -/
def shoveJoint : Joint last where
  cut := shoveCut
  eff := ShoveStep
  need := Ready
  sound := by
    intro x c hpc hpre f n
    have hh := f.hold
    simp only [shoveCut, feetCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xB15A 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : Known (autoCells 5 1) c.p.ram := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    refine (shove_run at_ fl f.mem auto n).mono fun c' ⟨a, s⟩ => ?_
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a fun d hd => ?_⟩, s, fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
    simp only [shoveNew, feetNew, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_mem s.engine
    · exact odds_mem s.free
    · rcases s.lands with ⟨e, _⟩ | ⟨e, _⟩ <;> (show (VS.set [0, 2]).mem (c'.p.ram 0x1D) = true; rw [e]; decide)
    · exact one_mem s.one
    · exact one_mem (s.place.2.trans n.page)

/-! ## The loader's count by the scroll -/

theorem least {P : Nat → Prop} {n : Nat} (h : P n) : ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases a : ∃ k, k < n ∧ P k
    · obtain ⟨k, lt, hk⟩ := a; exact ih k lt hk
    · exact ⟨n, h, fun k hk => Nat.le_of_not_lt fun lt => a ⟨k, lt, hk⟩⟩

theorem Loads.mono {M t t' : Nat} (h : Loads M t r) (le : t ≤ t') (hM : M + t ≤ 735) : Loads M t' r := h.scrolled (u := 0) (fun _ _ => rfl) rfl (by omega) hM

structure TallyStep (r r' : Ram) : Prop where
  goes : ∀ t, t ≤ 88 → Loads 647 t r → Loads 647 t r'
  same : ∀ a, a < 0x800 → inRanges loadRanges a = false → r' a = r a

/-- `countJ`, for any count that holds and not only for the one by his pixel. -/
def tallyJ : Joint last where
  cut := loadCutM
  eff := TallyStep
  need r := ∃ t, t ≤ 88 ∧ Loads 647 t r
  sound := by
    intro x c hpc hpre f g
    have hh := f.hold
    simp only [loadCutM, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xAF6F 0xF9 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have z : c.p.ram 0x340 = 0 := by simpa [VS.mem] using VS.sub_sound h4 (known_mem hh 0x340)
    obtain ⟨t, ht⟩ := g
    obtain ⟨t, ⟨t88, l⟩, min⟩ := least (P := fun t => t ≤ 88 ∧ Loads 647 t c.p.ram) ht
    refine (count_run at_ fl f.mem z (by omega) t88 l).mono ?_
    rintro c' ⟨a, e, k⟩
    refine ⟨?_, ⟨fun t' h' l' => e.goes.mono (min t' ⟨h', l'⟩) (by omega), e.same⟩, fun i hi => ?_⟩
    · rcases k with k | k
      · exact ⟨_, List.mem_cons_self, past_fit f h1 h3 a k⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), past_fit f h1 h3 a k⟩
    · have := List.all_eq_true.1 loads_spare i (List.mem_append_right _ hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
      exact a.same i this.1 this.2
end

/-! ## His movement -/

set_option maxHeartbeats 4000000 in
/-- From rest his speed is 2 at most. -/
theorem from_rest (x : X) (st coll area : UInt8) (hc : coll &&& 1 = 1) (h : x.v = 0) : (stepX x st 1 area 0 0 5 1 coll).v ≤ 2 := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [stepX, xPhysics, animSpeed, imposeFriction, tbl3, bne] at *
  bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- His place behind his movement. If he was a pixel past the screen's edge he may lose that one; the screen goes no further than he. -/
theorem shove_c (a : HC) (v lock : UInt8) (ok : v ≤ 0x28) (e : edge a = true) (lo : 0xC6B ≤ a.P) (one : 1 ≤ a.D) (d : a.D ≤ 0xF0)
    (seen : a.D < 0xF0 ∨ (a.P = 0xC6E ∧ v ≤ 2)) (hi : a.P < 0xCC3) :
    let b := Smb.Bound.SpeedPlay.scC (Smb.Bound.SpeedPlay.mvC a v) lock 1
    (a.D < 0xF0 → a.P ≤ b.P ∧ b.L - a.L ≤ b.P - a.P) ∧ (a.D = 0xF0 → 0xC6D ≤ b.P ∧ b.L - a.L ≤ b.P - 0xC6D) ∧ a.L ≤ b.L ∧ b.D < 0xF0 ∧ 1 ≤ b.D ∧ (b.spd = v ∨ b.spd = 0) ∧
      q32 b ≤ q32 a + v.toUInt32 * 16 ∧ q32 a < 0x1800000 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [edge, HC.L, HC.P, HC.D, HC.R, Smb.Bound.SpeedLink.pos16, Bool.and_eq_true, beq_iff_eq] at *
  simp only [Smb.Bound.SpeedPlay.scC, Smb.Bound.SpeedPlay.mvC, movePlayerHorizontally, q32, HC.P, HC.D, HC.L, HC.R, Smb.Bound.SpeedLink.pos16]
  bv_decide

/-- Behind his movement, in front of the collision. -/
structure Moved5 (q y : Ram) : Prop where
  ready : Ready y
  around : Around y
  inside : 1 ≤ (hc y).D
  seen : (hc y).D < 0xF0
  fall : gentle (y 0x9F) (y 0x433) (y 0x70A) = true
  load : ∃ t, Loads 647 t y ∧ 0xC6B + t ≤ (hc y).P.toNat
  stays : q 0xCE = floorAt q → floorAt q ≤ y 0xCE
  far : pace y ≤ pace q + gainL false (nextV q)

section
attribute [local irreducible] last clearSky clearMap way loaderCells

set_option maxRecDepth 20000 in
/-- **Behind his movement.** On the floor he does not rise. -/
theorem Shoved.moves (h : Shoved q) (pad : q 0x6FC = 1) (dry : q 0x74E ≠ 0) (short : Short q) (st : Stepped q y) : Moved5 q y := by
  have hi := (h.amb.near short.near).1
  have ag := st.agree (steady st.dry h.amb.steer)
  obtain ⟨lock, hm⟩ := hc_auto (r := q) st.dry.spring h.amb.engine dry pad
  have hb := (agree_hc ag).trans hm
  obtain ⟨p1, p2, p3, p4, v28⟩ := auto_place h.amb pad dry short.near st
  obtain ⟨m1, m2⟩ := pixel_of (r := q) h.amb.far (by clear hb hm; generalize (hc q).P = u at *; bv_decide)
  obtain ⟨n1, n2⟩ := pixel_of p1 p2
  obtain ⟨hale, -⟩ := auto_moved h.amb.engine dry pad h.amb.run h.amb.steer (h.amb.near short.near).2 st (Follow.Still.refl _ _) rfl (.inl rfl)
  -- his speed
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := auto_cells q h.amb.engine dry pad
  have step := Smb.Bound.Opening33.read_raw (source q)
  rw [Stride.source_x, c1, c2, c3, c4, c5, c6, c7, c8, h.amb.run] at step
  have v : speed q = nextV q := congrArg X.v step
  have seen : (hc q).D < 0xF0 ∨ ((hc q).P = 0xC6E ∧ speed q ≤ 2) := h.seen.imp id fun ⟨a, b⟩ => ⟨a, by rw [v]; exact from_rest _ _ _ _ h.amb.free b⟩
  have c := shove_c (hc q) (speed q) lock v28 h.amb.steer.edge h.amb.far h.inside h.wide seen hi
  simp only at c
  rw [← hb] at c
  obtain ⟨d1, d2, d3, d5, d6, d7, d8, d9⟩ := c
  have far : pace y ≤ pace q + gainL false (nextV q) := by
    rw [← v, gain_small _ v28]
    have k := UInt32.le_iff_toNat_le.1 d8
    have k3 := UInt32.lt_iff_toNat_lt.1 d9
    have s := (speed q).toNat_lt
    simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32, UInt32.reduceToNat] at k k3
    unfold pace; omega
  have after : (hc y).P < 0xCC3 := (near_c _ hale.firm.shown p1 (by generalize (hc y).P = u at p2 ⊢; bv_decide)
    (UInt32.lt_iff_toNat_lt.2 (show pace y < 3267 * 256 from Nat.lt_of_le_of_lt far short.next))).1
  have after' := UInt16.lt_iff_toNat_lt.1 after
  have t2 : (0xCC3 : UInt16).toNat = 0xCC3 := rfl
  have p1' := UInt16.le_iff_toNat_le.1 p1
  have t1 : (0xC6B : UInt16).toNat = 0xC6B := rfl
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
  have scene {a : UInt16} (ha : a ∈ sceneCells) (n : a ≠ 0x73D) : y a = q a := st.same a (scene_moves a ha n).1 (scene_moves a ha n).2
  obtain ⟨k1, k2, k3⟩ := scene_due
  have around : Around y := by
    refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩
    · rw [scene (k3 d hd).1 (k3 d hd).2]; exact h.around.idle d hd
    · rw [scene (way_in (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩))) (k2 d hd)]; exact h.around.way d hd
    · have := sky_moves d.1 (List.mem_map.2 ⟨d, hd, rfl⟩)
      rw [st.same _ this.1 this.2]; exact h.around.sky d hd
  -- the scroll goes no further than he
  obtain ⟨u, hu, u73, usc⟩ := move_both st.dry.spring h.amb.steer.speed h.amb.steer.edge
  have hu := UInt8.le_iff_toNat_le.1 hu
  simp only [UInt8.reduceToNat] at hu
  have s1 : Scroll.screen y = (hc q).L.toNat + u.toNat := by
    have e1 : Scroll.screen y = Scroll.screen (moveRam q) := by unfold Scroll.screen; rw [ag 0x71A (by decide), ag 0x71C (by decide)]
    have l := UInt16.lt_iff_toNat_lt.1 (h.amb.near short.near).2
    have : (0xFF00 : UInt16).toNat = 0xFF00 := rfl
    rw [e1, usc, screen_left, Nat.mod_eq_of_lt (by omega)]
  have load : ∃ t, Loads 647 t y ∧ 0xC6B + t ≤ (hc y).P.toNat := by
    obtain ⟨t, l, l1, l2⟩ := h.load
    have hi' := UInt16.lt_iff_toNat_lt.1 hi
    have go : 0xC6B + (t + u.toNat) ≤ (hc y).P.toNat := by
      have uL : (hc y).L.toNat - (hc q).L.toNat = u.toNat := by rw [← screen_left y, s1]; omega
      by_cases w : (hc q).D = 0xF0
      · obtain ⟨a, b⟩ := d2 w
        have a' := UInt16.le_iff_toNat_le.1 a
        have b' := UInt16.le_iff_toNat_le.1 b
        have t3 : (0xC6D : UInt16).toNat = 0xC6D := rfl
        rw [UInt16.toNat_sub_of_le _ _ d3, UInt16.toNat_sub_of_le _ _ a] at b'
        have := l2 w
        omega
      · have lt : (hc q).D < 0xF0 := by
          have a := h.wide
          revert w a; generalize (hc q).D = d; intro w a; bv_decide
        obtain ⟨a, b⟩ := d1 lt
        have a' := UInt16.le_iff_toNat_le.1 a
        have b' := UInt16.le_iff_toNat_le.1 b
        rw [UInt16.toNat_sub_of_le _ _ d3, UInt16.toNat_sub_of_le _ _ a] at b'
        omega
    refine ⟨t + u.toNat, l.scrolled (u := u.toNat) (fun a ha => scene (loader_in ha) (k1 a ha)) ?_ (Nat.le_refl _) (by omega), go⟩
    obtain ⟨i, g⟩ := l
    have := g.due
    rw [ag 0x73D (by decide), u73, UInt8.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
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
  refine ⟨⟨n1, f1, by rw [f3]; exact h.state, (gentle_rest f2).2, y57, ?_, around.map⟩, around, d6, d5, f2, load, stays, far⟩
  rcases onto (y 0x86) (by omega) (by omega) with o | o | o
  · refine .inl ⟨o, ?_⟩
    by_cases bl : q 0x86 < 0x6D
    · have : floorAt q = 0xA0 := ite_eq_left bl
      rw [this] at deep; exact deep
    · exfalso
      have : ∀ u ∈ onBlock, u.toNat < 0x6D := by unfold onBlock; decide
      have o := this _ o
      have bl := UInt8.not_lt.1 bl
      have bl := UInt8.le_iff_toNat_le.1 bl
      rw [show (0x6D : UInt8).toNat = 0x6D from rfl] at bl
      by_cases w : (hc q).D = 0xF0
      · have a' := UInt16.le_iff_toNat_le.1 (d2 w).1
        have t3 : (0xC6D : UInt16).toNat = 0xC6D := rfl
        omega
      · have lt : (hc q).D < 0xF0 := by
          have a := h.wide
          revert w a; generalize (hc q).D = d; intro w a; bv_decide
        have a' := UInt16.le_iff_toNat_le.1 (d1 lt).1
        omega
  · exact .inr (.inl ⟨o, wide⟩)
  · exact .inr (.inr ⟨o, wide⟩)

/-- In front of the collision. -/
theorem Shoved.lands (h : Shoved r) (short : Short r) (dry : r 0x74E ≠ 0) (down : FreeDown clearHead r x) (auto : Autoed x y) :
    ∃ q, (∀ {a : UInt16}, a ∈ clearOwn → q a = r a) ∧ pace q = pace r ∧ nextV q = nextV r ∧ Moved5 q y := by
  have down' : FreeDown strollHead r x := ⟨down.tick, down.side, fun a ha => down.same a (stroll_cells.1 a ha)⟩
  obtain ⟨q, qx, stp, old, clock, xq, paceq, sq, hq, pad, dq, nq⟩ := start down' auto h.amb short.near dry
  have k {a : UInt16} (ha : a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt) : q a = r a := by
    obtain ⟨c1, _, c3, c4, c5, c6⟩ := clear_cells ha
    exact (qx a c5 c6).trans (down.same a c1 c3 c4)
  have cq := h.same hq (fun a ha => k ha) (h.amb.near short.near).1
  have nv : nextV q = nextV r := by unfold nextV; rw [xq, k (a := 0x1D) (.inl (by decide)), old (a := 0x74E) (by decide) (by decide), old (a := 0x490) (by decide) (by decide)]
  exact ⟨q, fun ha => k (.inl ha), paceq, nv, cq.moves pad dq (short.same (same_place fun a ha => k (.inl (by revert ha; revert a; decide))).2.2 paceq nv) stp⟩

/-- Behind his movement he is in one of the three bands. -/
theorem Shoved.band (h : Shoved r) (short : Short r) (dry : r 0x74E ≠ 0) (down : FreeDown clearHead r x) (auto : Autoed x y) :
    ∃ l ∈ clearBands, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  obtain ⟨_, _, _, _, l⟩ := h.lands short dry down auto
  have down' : FreeDown strollHead r x := ⟨down.tick, down.side, fun a ha => down.same a (stroll_cells.1 a ha)⟩
  obtain ⟨q, qx, stp, old, clock, xq, paceq, sq, hq, pad, dq, nq⟩ := start down' auto h.amb short.near dry
  obtain ⟨a1, a2, a3⟩ := auto_pads hq.engine dq pad
  have ag := stp.agree (steady stp.dry sq)
  have b1 : y 0x0A = 0 := (ag _ (by decide)).trans a1
  have b2 : y 0x0B = 0 := (ag _ (by decide)).trans a2
  have b3 : y 0x0C = 1 := (ag _ (by decide)).trans a3
  have b4 : odds.mem (y 0x490) = true := odds_mem (by rw [stp.same _ (by decide) (by decide), old (by decide) (by decide)]; exact h.amb.free)
  have b5 : (VS.set [0, 1, 2]).mem (y 0x1D) = true := by rcases l.ready.state with k | k <;> rw [k] <;> decide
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
    · exact one_mem l.ready.page
    · simpa [VS.mem] using hp
  rcases l.ready.spot with k | k | k
  · exact ⟨_, List.mem_cons_self .., at_ _ k.1⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), at_ _ (by simp [k.1])⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), at_ _ k.1⟩
end

/-! ## The frame -/

def shoveHeadJs : List (Station last) :=
  [(.must, pauseJoint last last_limits, clearHead), (.gate, masterJ, clearHead), (.must, strideClear, clearPast), (.must, shoveJoint, clearPast)]
def shoveTailJs : List (Station last) := [(.must, tallyJ, clearTail)]

theorem shove_kinds : last.Kinds clearWatch stClear (0xAEF6, lastClear) clearHead shoveHeadJs clearTail shoveTailJs where
  start := clear_start
  gate := ⟨_, clear_gate⟩
  head := ⟨_, shove_head⟩
  tail := ⟨_, clear_tail⟩
  within := clear_within
  ext := Area.routine last_loader
  low := last_low

section
attribute [local irreducible] last clearSky clearMap way loaderCells skyAt

theorem Ready.same (h : Ready y) (k : ∀ a, a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt → z a = y a) (ar : Around z) : Ready z := by
  have o {a : UInt16} (h : a ∈ clearOwn) : z a = y a := k a (.inl h)
  exact ⟨(o (by decide)).trans h.page, (o (by decide)).trans h.one, by rw [o (by decide)]; exact h.state, by rw [o (by decide)]; exact h.fall, by rw [o (by decide)]; exact h.pace,
    by rw [o (a := 0x86) (by decide), o (a := 0xCE) (by decide)]; exact h.spot, ar.map⟩

/-- The collision reads the cells that `y` has, wherever the box checker looks at them. -/
theorem Shoved.goes (h : Shoved r) (short : Short r) (dry : r 0x74E ≠ 0) (t : Trip false true clearHead (effs2 shoveHeadJs) r s) :
    ∃ q y p z, (∀ {a : UInt16}, a ∈ clearOwn → q a = r a) ∧ pace q = pace r ∧ nextV q = nextV r ∧ Moved5 q y ∧ clearPast.Still y p ∧ ShoveStep p z ∧ clearPast.Still z s := by
  obtain ⟨a, b, s1, k, t⟩ := t.must
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s2, down, t⟩
  · cases t.1
  · cases t.2.1
  obtain ⟨x, y, s3, auto, t⟩ := t.must
  obtain ⟨p, z, s4, feet, t⟩ := t.must
  obtain ⟨q, k, pq, nv, m⟩ := h.lands short dry (.of clear_watches (s1.trans s2) down s3) auto
  exact ⟨q, y, p, z, k, pq, nv, m, s4, feet, t.2⟩

theorem shove_halt (t : Trip true false clearHead (effs2 shoveHeadJs) r e) : clearHead.Still r e := by
  obtain ⟨a, b, s, k, t⟩ := t.must
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s', down, t⟩
  · cases t.1
  · exact s.trans t.2.2
  obtain ⟨x, y, s3, _, t⟩ := t.must
  obtain ⟨p, z, s4, _, t⟩ := t.must
  cases t.1

theorem held_past : ∀ a, a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt ∨ a ∈ ([0x0E, 0x490, 0x400] : List UInt16) → a ∈ clearPast.held := by
  have h : ((clearOwn ++ (sceneCells ++ (skyAt ++ [0x0E, 0x490, 0x400]))).all fun a => clearPast.held.contains a) = true := by native_decide
  intro a ha
  simpa using List.all_eq_true.1 h a (by simpa [or_assoc] using ha)
/-- The collision leaves the scene alone. -/
theorem shove_scene : ∀ a, a ∈ sceneCells ∨ a ∈ skyAt ∨ a ∈ ([0x71A, 0x71C, 0x400, 0x45, 0x70A] : List UInt16) → a < 0x800 ∧ inRanges shoveRanges a = false := by
  have h : ((sceneCells ++ (skyAt ++ [0x71A, 0x71C, 0x400, 0x45, 0x70A])).all fun a => decide (a < 0x800) && !inRanges shoveRanges a) = true := by native_decide
  intro a ha
  simpa using List.all_eq_true.1 h a (by simpa [or_assoc] using ha)

/-- **The second half** keeps his cells, the map and the count. -/
theorem tally_keeps (h : Around s) (t : Trip true true clearTail (effs2 shoveTailJs) s e) :
    (∀ i, i ∈ clearOwn ∨ i ∈ strollTail.held → e i = s i) ∧ Around e ∧ ∀ n, n ≤ 88 → Loads 647 n s → Loads 647 n e := by
  obtain ⟨u, v, s1, j, t⟩ := t.must
  have j : TallyStep u v := j
  have s2 : clearTail.Still v e := t.2
  have k1 : ∀ a ∈ wayHeld, u a = s a := fun a ha => s1.1 a (clear_kept.2.2 a ha)
  have k2 : ∀ a ∈ wayHeld, e a = v a := fun a ha => s2.1 a (clear_kept.2.2 a ha)
  have through {a : UInt16} (c : a ∈ clearTail.held ∧ a < 0x800 ∧ inRanges loadRanges a = false) : e a = s a :=
    (s2.1 a c.1).trans ((j.same a c.2.1 c.2.2).trans (s1.1 a c.1))
  have spare {l : Cells} (h : (l.all fun d => decide (d.1 < 0x800) && !inRanges loadRanges d.1) = true) : ∀ d ∈ l, v d.1 = u d.1 := by
    intro d hd
    have := List.all_eq_true.1 h d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact j.same _ this.1 this.2
  have load {a : UInt16} (ha : a ∈ loaderCells) : a ∈ wayHeld := List.mem_append_left _ (List.mem_append_right _ ha)
  refine ⟨fun i hi => hi.elim (fun h => through (clear_kept.1 i h)) fun h => through (stroll_cells.2.1 i h), ⟨?_, ?_, fun d hd => ?_⟩, fun n hn l => ?_⟩
  · intro d hd
    rcases List.mem_append.1 (show d ∈ ([(0x26, .set [0]), (0x27, .set [0])] : Cells) ++ [(0x3EC, .set [0]), (0x3ED, .set [0])] from hd) with hd' | hd'
    · have x1 : d.2.mem (u d.1) = true := loose_mem s1.2 hd' (h.idle d hd)
      have x2 : d.2.mem (v d.1) = true := by rw [spare idle_spare d hd]; exact x1
      exact loose_mem s2.2 hd' x2
    · have c : d.1 ∈ wayHeld := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
        rcases hd' with rfl | rfl <;> simp [wayHeld]
      rw [k2 _ c, spare idle_spare d hd, k1 _ c]; exact h.idle d hd
  · refine way_same (r := v) (fun d hd => ?_) k2
    rw [spare way_spare d hd]
    exact way_same h.way k1 d hd
  · rw [through (clear_kept.2.1 _ (sky_in d hd))]; exact h.sky d hd
  · exact (j.goes n hn (l.same (fun a ha => k1 a (load ha)) (k1 _ (by simp [wayHeld])) (by omega))).same (fun a ha => k2 a (load ha)) (k2 _ (by simp [wayHeld])) (by omega)

/-- A pixel further. -/
theorem push_one (a b : HC) (l : b.L = a.L) (g : b.pg = a.pg) (x : a.px = 0x6D) (y : b.px = 0x6E) : b.P = a.P + 1 ∧ b.D = a.D + 1 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  obtain ⟨pg', px', sub', lp', lx', rp', rx', plat', spd', xs', p755', t785', fc'⟩ := b
  simp only [HC.L, HC.P, HC.D, Smb.Bound.SpeedLink.pos16] at *
  constructor <;> bv_decide

theorem page_c (a : HC) (s : shown a = true) (lo : 0xC6B ≤ a.P) (w : a.P < 0xFF00) (h : q32 a < 814336) : a.P < 0xC6D := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [shown, HC.L, HC.P, HC.D, Smb.Bound.SpeedLink.pos16, q32] at *
  bv_decide

/-- Behind the collision and the second half. -/
theorem Moved5.shoved (m : Moved5 q y) (f : ShoveStep p z) (s1 : clearPast.Still y p) (s2 : clearPast.Still z s) (amb : Ambling e)
    (k : ∀ i, i ∈ clearOwn ∨ i ∈ strollTail.held → e i = s i) (ar : Around e) (lo : ∀ n, n ≤ 88 → Loads 647 n s → Loads 647 n e) :
    Shoved e ∧ (y 0x86 < 0x6D → pace e = pace y ∧ (floorAt q ≤ y 0xCE → e 0x1D = 0 ∧ e 0xCE = 0xA0)) := by
  have a1 {a : UInt16} (ha : a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt ∨ a ∈ ([0x0E, 0x490, 0x400] : List UInt16)) : p a = y a := s1.1 a (held_past a ha)
  have a2 {a : UInt16} (ha : a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt ∨ a ∈ ([0x0E, 0x490, 0x400] : List UInt16)) : s a = z a := s2.1 a (held_past a ha)
  have o {a : UInt16} (ha : a ∈ clearOwn) : e a = z a := (k a (.inl ha)).trans (a2 (.inl ha))
  have o1 {a : UInt16} (ha : a ∈ clearOwn) : p a = y a := a1 (.inl ha)
  have still {a : UInt16} (ha : a ∈ clearOwn) (n : a ∈ ([0x71A, 0x71C, 0x400, 0x45, 0x70A] : List UInt16)) : e a = y a :=
    (o ha).trans ((f.same a (shove_scene a (.inr (.inr n))).1 (shove_scene a (.inr (.inr n))).2).trans (o1 ha))
  have pg : e 0x6D = y 0x6D := (o (by decide)).trans (f.place.2.trans (o1 (by decide)))
  have eL : (hc e).L = (hc y).L := by simp only [hc, HC.L, still (a := 0x71A) (by decide) (by decide), still (a := 0x71C) (by decide) (by decide)]
  have e1 : e 0x1D = z 0x1D := o (by decide)
  have e2 : e 0x9F = z 0x9F := o (by decide)
  have e3 : e 0x433 = z 0x433 := o (by decide)
  have e4 : e 0xCE = z 0xCE := o (by decide)
  have fp : floorAt p = floorAt y := floor_same (o1 (by decide))
  -- where he is
  have place : ((hc e).P = (hc y).P ∧ (hc e).D = (hc y).D ∧ e 0x86 = y 0x86) ∨ ((hc y).P = 0xC6D ∧ (hc e).P = 0xC6E ∧ (hc e).D = (hc y).D + 1 ∧ e 0x57 = 0 ∧ y 0x86 = 0x6D ∧ e 0x86 = 0x6E) := by
    rcases f.place.1 with ⟨a, _⟩ | ⟨a, b, c⟩
    · have x : e 0x86 = y 0x86 := (o (by decide)).trans (a.trans (o1 (by decide)))
      refine .inl ⟨by simp only [hc, HC.P, pg, x], ?_, x⟩
      simp only [HC.D, eL]; simp only [hc, HC.P, pg, x]
    · have x : y 0x86 = 0x6D := (o1 (by decide)).symm.trans a
      have x' : e 0x86 = 0x6E := (o (by decide)).trans b
      obtain ⟨g1, g2⟩ := push_one (hc y) (hc e) eL pg x x'
      have c6 : (hc y).P = 0xC6D := by
        show Smb.Bound.SpeedLink.pos16 (y 0x6D) (y 0x86) = _
        rw [m.ready.page, x]; decide
      exact .inr ⟨c6, by rw [g1, c6]; decide, g2, (o (by decide)).trans c, x, x'⟩
  have fl : floorAt e = floorAt y := by
    rcases place with ⟨_, _, a⟩ | ⟨_, _, _, _, a, b⟩
    · exact floor_same a
    · unfold floorAt; rw [a, b]; decide
  have yP := m.ready.page
  have near : (hc y).P ≤ 0xCC2 := by
    have hx : (y 0x86).toNat ≤ 0xC2 := by
      have b1 : ∀ u ∈ onBlock, u.toNat ≤ 0xC2 := by unfold onBlock; decide
      have b2 : ∀ u ∈ beyond, u.toNat ≤ 0xC2 := by native_decide
      rcases m.ready.spot with a | a | a
      · exact b1 _ a.1
      · rw [a.1]; decide
      · exact b2 _ a.1
    have := px_P (r := y)
    unfold Push.px at this
    rw [yP, show (0x0C : UInt8).toNat = 12 from rfl] at this
    exact UInt16.le_iff_toNat_le.2 (by rw [← this]; show _ ≤ 0xCC2; omega)
  have near := UInt16.le_iff_toNat_le.1 near
  rw [show (0xCC2 : UInt16).toNat = 0xCC2 from rfl] at near
  refine ⟨⟨amb, ?_, ?_, ?_, ar, ?_, (o (by decide)).trans f.one, ?_, ?_, ?_, fun t => ?_⟩, fun px => ⟨?_, fun up => ?_⟩⟩
  · rcases place with ⟨_, a, _⟩ | ⟨_, _, a, _⟩ <;> rw [a]
    · exact m.inside
    · have i := m.inside; have j := m.seen
      revert i j; generalize (hc y).D = d; intro i j; bv_decide
  · have j := m.seen
    rcases place with ⟨_, a, _⟩ | ⟨_, _, a, _⟩ <;> rw [a] <;> (revert j; generalize (hc y).D = d; intro j; bv_decide)
  · rcases place with ⟨_, a, _⟩ | ⟨_, a, _, b, _⟩
    · rw [a]; exact .inl m.seen
    · exact .inr ⟨a, b⟩
  · obtain ⟨n, l, le⟩ := m.load
    have h1 (a : UInt16) (ha : a ∈ loaderCells ∨ a = 0x73D) : s a = y a := by
      have sc : a ∈ sceneCells := ha.elim loader_in fun e => by rw [e]; exact due_in
      exact (a2 (.inr (.inl sc))).trans ((f.same a (shove_scene a (.inl sc)).1 (shove_scene a (.inl sc)).2).trans (a1 (.inr (.inl sc))))
    refine ⟨n, lo n (by omega) (l.same (fun a ha => h1 a (.inl ha)) (h1 _ (.inr rfl)) (by omega)), ?_, fun w => ?_⟩
    · rcases place with ⟨a, _⟩ | ⟨a, b, _⟩
      · rw [a]; exact le
      · rw [a, show (0xC6D : UInt16).toNat = 0xC6D from rfl] at le
        rw [b, show (0xC6E : UInt16).toNat = 0xC6E from rfl]; omega
    · rcases place with ⟨_, a, _⟩ | ⟨a, _⟩
      · rw [a] at w; have j := m.seen; rw [w] at j; exact absurd j (by decide)
      · rw [a, show (0xC6D : UInt16).toNat = 0xC6D from rfl] at le; omega
  · rw [e1]; rcases f.lands with ⟨t, _⟩ | ⟨t, _⟩ <;> rw [t] <;> simp
  · rw [e2, e3, still (a := 0x70A) (by decide) (by decide)]
    rcases f.lands with ⟨_, _, t1, t2, _⟩ | ⟨_, _, t1, t2⟩ <;> rw [t1, t2]
    · rw [o1 (a := 0x9F) (by decide), o1 (a := 0x433) (by decide)]; exact m.fall
    · exact (gentle_rest m.fall).1
  · rw [e4, fl]
    rcases f.lands with ⟨_, t, _, _, lt⟩ | ⟨_, t, _⟩ <;> rw [t]
    · rw [fp] at lt; exact UInt8.le_of_lt lt
    · rw [fp]; exact UInt8.le_refl _
  · rw [e4, fl] at t
    rw [e2]
    rcases f.lands with ⟨_, t', _, _, lt⟩ | ⟨_, _, t', _⟩
    · rw [t'] at t; rw [fp, t] at lt; exact absurd lt (UInt8.lt_irrefl _)
    · exact t'
  · have x : e 0x86 = y 0x86 := by
      rcases place with ⟨_, _, a⟩ | ⟨_, _, _, _, a, _⟩
      · exact a
      · rw [a] at px; exact absurd px (by decide)
    refine same_pace fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact pg
    · exact x
    · exact still (by decide) (by decide)
    · exact still (by decide) (by decide)
    · exact (k _ (.inr (by decide))).trans ((a2 (.inr (.inr (.inr (by decide))))).trans ((f.same _ (shove_scene _ (.inr (.inr (by decide)))).1 (shove_scene _ (.inr (.inr (by decide)))).2).trans
        (a1 (.inr (.inr (.inr (by decide)))))))
  · have fy : floorAt y = 0xA0 := ite_eq_left px
    have fq : 0xA0 ≤ p 0xCE := by
      rw [o1 (by decide)]
      refine UInt8.le_trans ?_ up
      unfold floorAt; split <;> decide
    rw [e1, e4]
    rcases f.lands with ⟨_, _, _, _, lt⟩ | ⟨a, b, _⟩
    · rw [fp, fy] at lt; exact absurd lt (UInt8.not_lt.2 fq)
    · exact ⟨a, b.trans (fp.trans fy)⟩

/-- **What a frame does.** `moved`: the block may have pushed him; but not if by his speed he is still in front of pixel 3181, and if he stood on the block he does so still. -/
inductive Pushed5 (r e : Ram) : Prop
  | paused : (∀ a ∈ strollTail.held, e a = r a) → (r 0xCE = floorAt r → r 0x86 < 0x6D → e 0xCE = 0xA0) → Shoved e → Pushed5 r e
  | moved : MasterTick r e → Stroll true 0 (stroller 0 r) (stroller 0 e) → Shoved e →
      (pace r + gainL false (nextV r) < 3181 * 256 → pace e ≤ pace r + gainL false (nextV r) ∧ (r 0xCE = floorAt r → e 0x1D = 0 ∧ e 0xCE = 0xA0)) → Pushed5 r e

/-- **One frame of the walk on the clear way**, up to the door and with the push of the block. -/
theorem shove_frame {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (auto : c.p.ram 0x70B = 0) (h : Shoved c.p.ram)
    (short : Short c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ r 0x759 = c.p.ram 0x759 ∧ Pushed5 c.p.ram r) c' := by
  have dry := Halt.last_dry _ he.ram.mem
  have any := stroll_any he coins auto h.amb short.near
  have needs : Needs2 clearHead shoveHeadJs c.p.ram := by
    refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
    have e : b = a := e
    subst e
    refine ⟨fun e => (by cases e), fun p s' => ⟨trivial, fun d down => ?_⟩⟩
    refine ⟨fun e => (by cases e), fun x s3 => ⟨⟨trivial, fun y _ w => h.band short dry (.of clear_watches (s.trans s') down s3) w⟩, fun y w => ⟨fun e => (by cases e), fun p s4 => ⟨?_, fun _ _ => trivial⟩⟩⟩⟩
    obtain ⟨q, _, _, _, m⟩ := h.lands short dry (.of clear_watches (s.trans s') down s3) w
    have k (a : UInt16) (ha : a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt) : p a = y a := s4.1 a (clear_cells ha).2.1
    exact m.ready.same k (m.around.same fun a ha => k a (.inr ha))
  -- the scene behind the first half
  have half {s : Ram} (t : Trip false true clearHead (effs2 shoveHeadJs) c.p.ram s) : Around s ∧ ∃ n, n ≤ 88 ∧ Loads 647 n s := by
    obtain ⟨q, y, p, z, _, _, _, m, s1, f, s2⟩ := h.goes short dry t
    have k (a : UInt16) (ha : a ∈ sceneCells ∨ a ∈ skyAt) : s a = y a := by
      have sc := shove_scene a (ha.elim .inl fun x => .inr (.inl x))
      exact (s2.1 a (clear_cells (.inr ha)).2.1).trans ((f.same a sc.1 sc.2).trans (s1.1 a (clear_cells (.inr ha)).2.1))
    obtain ⟨n, l, le⟩ := m.load
    have near : (hc y).P.toNat ≤ 0xCC2 := by
      have hx : (y 0x86).toNat ≤ 0xC2 := by
        have b1 : ∀ u ∈ onBlock, u.toNat ≤ 0xC2 := by unfold onBlock; decide
        have b2 : ∀ u ∈ beyond, u.toNat ≤ 0xC2 := by native_decide
        rcases m.ready.spot with a | a | a
        · exact b1 _ a.1
        · rw [a.1]; decide
        · exact b2 _ a.1
      have := px_P (r := y)
      unfold Push.px at this
      rw [m.ready.page, show (0x0C : UInt8).toNat = 12 from rfl] at this
      omega
    exact ⟨m.around.same k, n, by omega, l.same (fun a ha => k a (.inl (loader_in ha))) (k _ (.inl due_in)) (by omega)⟩
  have x := shove_kinds.route he (fun d hd => ?_) needs fun s _ _ t => ?_
  rotate_left
  · rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · simp only [stStroll, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | hd | rfl | rfl
        · exact one_mem h.amb.engine
        · exact coins d hd
        · exact one_mem auto
        · exact one_mem h.amb.task
      · exact h.around.idle d hd
    · exact h.around.map d hd
  · obtain ⟨_, n, hn, l⟩ := half t
    refine ⟨fun e => (by cases e), fun a st => ⟨?_, fun _ _ => trivial⟩⟩
    have w {a' : UInt16} (ha : a' ∈ wayHeld) : a a' = s a' := st.1 a' (clear_kept.2.2 _ ha)
    exact ⟨n, hn, l.same (fun a' ha => w (List.mem_append_left _ (List.mem_append_right _ ha))) (w (by simp [wayHeld])) (by omega)⟩
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨_, a⟩ := any.2 n c' t
  obtain ⟨n1, e⟩ := x.2 n c' t
  refine ⟨n1, { e with ram := ⟨e.ram.1, a.ram.2.1, ?_⟩ }⟩
  rcases e.ram.2 with t | ⟨s, k, t, t'⟩
  · -- a pause
    have st := (shove_halt t).1
    have own {a : UInt16} (ha : a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt) := st a (clear_cells ha).1
    have old {a : UInt16} (ha : a ∈ strollHead.held) := st a (stroll_cells.1 a ha)
    exact .paused (fun a ha => old (by revert ha; revert a; decide)) (fun E px => (own (a := 0xCE) (.inl (by decide))).trans (E.trans (ite_eq_left px))) (h.same (h.amb.same fun a ha => old ha) (fun a ha => own ha) (h.amb.near short.near).1)
  obtain ⟨ar, _⟩ := half t
  obtain ⟨kp, ar', lo⟩ := tally_keeps ar t'
  obtain ⟨q, y, p, z, kq, pq, nv, m, s1, f, s2⟩ := h.goes short dry t
  have g {a : UInt16} (ha : a ∈ ([0x0E, 0x490] : List UInt16)) : c'.p.ram a = z a := by
    have i : ∀ a ∈ ([0x0E, 0x490] : List UInt16), a ∈ strollTail.held ∧ a ∈ ([0x0E, 0x490, 0x400] : List UInt16) := by decide
    exact (kp a (.inr (i a ha).1)).trans (s2.1 a (held_past a (.inr (.inr (.inr (i a ha).2)))))
  cases a.ram.2.2.2 with
  | paused same amb =>
    obtain ⟨sh, early⟩ := m.shoved f s1 s2 amb kp ar' lo
    refine .paused same (fun E px => ?_) sh
    have x : c'.p.ram 0x86 = z 0x86 := (kp _ (.inl (by decide))).trans (s2.1 _ (held_past _ (.inl (by decide))))
    have x' : c'.p.ram 0x86 = c.p.ram 0x86 := same _ (by decide)
    have y6 : y 0x86 < 0x6D := by
      rcases f.place.1 with ⟨w, _⟩ | ⟨_, w, _⟩
      · rw [← s1.1 _ (held_past _ (.inl (by decide))), ← w, ← x, x']; exact px
      · rw [← x, x'] at w; rw [w] at px; exact absurd px (by decide)
    refine ((early y6).2 (m.stays ?_)).2
    rw [kq (by decide), floor_same (e := q) (r := c.p.ram) (kq (by decide))]; exact E
  | wall _ _ _ w => rw [g (by decide), f.free] at w; exact absurd w (by decide)
  | off _ w => rw [g (by decide), f.engine] at w; exact absurd w (by decide)
  | moved tick str amb =>
    obtain ⟨sh, early⟩ := m.shoved f s1 s2 amb kp ar' lo
    refine .moved tick str sh fun lt => ?_
    have far := m.far
    rw [pq, nv] at far
    have px : y 0x86 < 0x6D := by
      obtain ⟨n, _, le⟩ := m.load
      have lo : 0xC6B ≤ (hc y).P := UInt16.le_iff_toNat_le.2 (by rw [show (0xC6B : UInt16).toNat = 0xC6B from rfl]; omega)
      have sh : shown (hc y) = true := by
        have j := m.seen
        unfold shown; simp only [decide_eq_true_eq]
        revert j; generalize (hc y).D = d; intro j; bv_decide
      have pg := px_P (r := y)
      unfold Push.px at pg
      rw [m.ready.page, show (0x0C : UInt8).toNat = 12 from rfl] at pg
      have w := (y 0x86).toNat_lt
      have hi : (hc y).P < 0xFF00 := UInt16.lt_iff_toNat_lt.2 (by rw [show (0xFF00 : UInt16).toNat = 0xFF00 from rfl]; omega)
      have b := UInt16.lt_iff_toNat_lt.1 (page_c _ sh lo hi (UInt32.lt_iff_toNat_lt.2 (show pace y < 814336 by omega)))
      rw [show (0xC6D : UInt16).toNat = 0xC6D from rfl] at b
      exact UInt8.lt_iff_toNat_lt.2 (show _ < 0x6D by omega)
    obtain ⟨a, b⟩ := early px
    refine ⟨by rw [a]; exact far, fun E => b (m.stays ?_)⟩
    rw [kq (by decide), floor_same (e := q) (r := c.p.ram) (kq (by decide))]; exact E
end

#print axioms shove_frame
end Smb.Level.Surface.Home
