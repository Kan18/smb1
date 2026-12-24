import Smb.Level.Surface.StrollPoleEdge
import Smb.Level.Surface.StrollPoleHeight
import Smb.Level.Surface.StrollFeet

/-!
# On the pole with `$0E` = 5 at any height: his routine and the collision as joints

`Cling`: he holds the pole between two frames. `clingJoint`, `$B0E9` to `$B15A`: with `$789` not 0 he hangs; at 0 he goes from `$C59` over to `$C67`, or from there to `$C6B`.
`poleFeetJoint`, `$B15A` to `$B15D`: at `$C59` and `$C67` he gets hold of the pole again, at `$C6B` he falls, or stands on the block. His height never changes, but that his
feet settle on the block. Nothing is asked of his size or of `$747`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)

variable {r e x y z : Ram}

/-- At rest, the scroll locked. -/
def clingHis : Cells := [(0x1D, .set [3]), (0x57, .set [0]), (0x705, .set [0]), (0x6D, .set [0x0C]), (0xB5, .set [1]), (0x490, .set [0xFD, 0xFF]), (0x70B, .set [0]),
  (0x723, .set locks), (0x74E, .set [1])]
/-- One of the two places. -/
def At5 (r : Ram) (p : UInt8 × UInt8) : Prop := r 0x86 = p.1 ∧ r 0x33 = p.2

/-- **He holds the pole with `$0E` = 5**, on either side, at any height from `$45` to `$A4`; the screen's left edge is anywhere from `$B7C` to `$C49`. -/
structure Cling (r : Ram) : Prop where
  engine : r 0x0E = 5
  task : r 0x746 = 0
  body : Known clingHis r
  place : ∃ p ∈ spots, At5 r p
  height : 0x45 ≤ r 0xCE ∧ r 0xCE ≤ 0xA4
  side : r 0x789 ≤ 0x18
  /-- The running timer is 0 when he comes off. -/
  run : r 0x783 ≤ 0x18 ∧ (r 0x86 = 0x67 → r 0x783 ≤ r 0x789)
  edge : (hc r).R = (hc r).L + 255
  screen : 0xB7C ≤ (hc r).L ∧ (hc r).L ≤ 0xC49
  world : World r
  sky : Known clearSky r

/-- The cells of `Cling` besides the world and the map; `$74E` is one of the loader's. -/
def clingOwn : List UInt16 := [0x0E, 0x746, 0x1D, 0x57, 0x705, 0x6D, 0xB5, 0x490, 0x70B, 0x723, 0x86, 0x33, 0xCE, 0x789, 0x783, 0x71A, 0x71B, 0x71C, 0x71D]

theorem shot_c (a : HC) (e : a.R = a.L + 255) (lo : 0xB7C ≤ a.L) (hi : a.L ≤ 0xC49) :
    (a.lp = 0x0B ∧ a.rp = 0x0C ∧ 0x7C ≤ a.lx ∧ 0x7B ≤ a.rx ∧ a.rx ≤ 0xFE ∧ (a.lx < 0x80 ∧ a.rx < 0x7F ∨ 0x80 ≤ a.lx ∧ 0x7F ≤ a.rx)) ∨ (a.lp = 0x0C ∧ a.rp = 0x0C ∧ a.lx = 0 ∧ a.rx = 0xFF) ∨
      (a.lp = 0x0C ∧ a.rp = 0x0D ∧ 1 ≤ a.lx ∧ a.lx ≤ 0x49 ∧ a.rx ≤ 0x48) := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [HC.L, HC.R, Smb.Bound.SpeedLink.pos16] at *
  bv_decide

theorem up_fit {a b : UInt8} {v : UInt8} (h1 : a ≤ v) (h2 : v ≤ b) : (VS.set (ups a.toNat b.toNat)).mem v = true :=
  ups_fit (UInt8.le_iff_toNat_le.1 h1) (UInt8.le_iff_toNat_le.1 h2)

/-- The screen is one of `allShots`. -/
theorem shots_of (e : (hc r).R = (hc r).L + 255) (h : 0xB7C ≤ (hc r).L ∧ (hc r).L ≤ 0xC49) : ∃ sc ∈ allShots, Known sc r := by
  have top (v : UInt8) : v ≤ 0xFF := by bv_decide
  rcases shot_c _ e h.1 h.2 with ⟨h1, h2, h3, h4, h5, w | w⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
  · refine ⟨edgeShot, List.mem_cons_self .., fun d hd => ?_⟩
    simp only [edgeShot, List.mem_cons, List.not_mem_nil, or_false] at hd
    obtain ⟨w1, w2⟩ := w
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_mem h1
    · exact one_mem h2
    · exact up_fit (a := 0x7C) (b := 0x7F) h3 (by show (hc r).lx ≤ 0x7F; bv_decide)
    · exact up_fit (a := 0x7B) (b := 0x7E) h4 (by show (hc r).rx ≤ 0x7E; bv_decide)
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_mem h1
    · exact one_mem h2
    · exact up_fit (a := 0x80) (b := 0xFF) w.1 (top _)
    · exact up_fit (a := 0x7F) (b := 0xFE) w.2 h5
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_mem h1
    · exact one_mem h2
    · exact one_mem h3
    · exact one_mem h4
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_mem h1
    · exact one_mem h2
    · exact up_fit (a := 1) (b := 0x49) h3 h4
    · exact up_fit (a := 0) (b := 0x48) (by bv_decide) h5

theorem cling_body (h : Known clingHis r) (m : last.Mem r) : Known clingBody r := by
  obtain ⟨g1, g2, g3, -⟩ := glob0 m
  obtain ⟨z1, z2, -⟩ := last_size m
  intro d hd
  have hd : d ∈ clingHis ++ [(0x754, .set [0, 1]), (0x714, .set [0, 4]), (0x70E, .set [0]), (0x704, .set [0]), (0x716, .set [0])] := hd
  rcases List.mem_append.1 hd with hd | hd
  · exact h d hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact z1
    · exact z2
    · exact one_mem g1
    · exact one_mem g2
    · exact one_mem g3

theorem Cling.map (h : Cling r) : Known clearMap r := fun d hd => by
  have hd : d ∈ way ++ clearSky := by unfold clearMap at hd; exact hd
  exact (List.mem_append.1 hd).elim (h.world.way d) (h.sky d)

/-! ## His routine -/

/-- **What his routine does on the pole.** -/
structure ClingStep (x y : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges goesRanges a = false → y a = x a
  height : y 0xCE = x 0xCE
  move : (x 0x789 ≠ 0 ∧ y 0x789 = x 0x789 ∧ ∃ p ∈ spots, At5 x p ∧ Known (clingPost p.1 p.2) y) ∨
    (x 0x789 = 0 ∧ y 0x789 = 0x18 ∧ ∃ p ∈ spots, At5 x p ∧ Known (clingPost (onward p.1) 2) y)

theorem stays_goes {a : UInt16} (h : inRanges goesRanges a = false) : inRanges staysRanges a = false := by
  have h : ∀ d ∈ goesRanges, (d.1 ≤ a && a ≤ d.2) = false := by simpa [inRanges] using h
  have : ∀ d ∈ staysRanges, (d.1 ≤ a && a ≤ d.2) = false := fun d hd => h d (List.mem_filter.1 hd).1
  simpa [inRanges] using this

theorem ups_of (h : 0x45 ≤ r 0xCE ∧ r 0xCE ≤ 0xA4) : ∃ ys ∈ highUps, r 0xCE ∈ ys := by
  have h1 := UInt8.le_iff_toNat_le.1 h.1; have h2 := UInt8.le_iff_toNat_le.1 h.2
  simp only [UInt8.reduceToNat] at h1 h2
  by_cases c : (r 0xCE).toNat ≤ 0x7F
  · exact ⟨_, List.mem_cons_self .., ups_mem (by omega) c⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ups_mem (by omega) (by omega)⟩

section
attribute [local irreducible] last clearMap heightCases clingPre poleMap holdHints goesRanges staysRanges

theorem cling_pre {sc : Cells} {p : UInt8 × UInt8} {ys ts : List UInt8} (b : Known clingBody r) (s : Known sc r) (auto : Known (autoCells 5 1) r) (h : At5 r p)
    (hy : r 0xCE ∈ ys) (ht : r 0x789 ∈ ts) : ∀ d ∈ clingPre sc p ys ts, d.2.mem (r d.1) = true := by
  unfold clingPre
  refine fit_setAll fun d hd => ?_
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with ((hd | rfl | rfl | rfl | rfl) | hd) | hd
  · exact b d hd
  · exact one_mem h.2
  · exact one_mem h.1
  · simpa [VS.mem] using hy
  · simpa [VS.mem] using ht
  · exact s d hd
  · exact auto d hd

theorem cling_run {c : Plan.Core} (at_ : At 0xB0E9 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram) (auto : Known (autoCells 5 1) c.p.ram) (h : Cling c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xB15A 0xF5 goesRanges c.p.ram c' ∧ ClingStep c.p.ram c'.p.ram := by
  have b := cling_body h.body m
  obtain ⟨p, hp, a5⟩ := h.place
  obtain ⟨sc, hs, ks⟩ := shots_of h.edge h.screen
  obtain ⟨ys, hy, y⟩ := ups_of h.height
  have h1 := UInt8.le_iff_toNat_le.1 h.height.1; have h2 := UInt8.le_iff_toNat_le.1 h.height.2
  simp only [UInt8.reduceToNat] at h1 h2
  have two : ∀ p ∈ spots, p.1 ∈ ([0x59, 0x67] : List UInt8) ∧ p.2 ∈ ([1, 2] : List UInt8) := by decide
  have tick : c.p.ram 0x789 ∈ ticks := by
    have := UInt8.le_iff_toNat_le.1 h.side
    simp only [UInt8.reduceToNat] at this
    exact List.mem_map.2 ⟨(c.p.ram 0x789).toNat, List.mem_range.2 (by omega), UInt8.ofNat_toNat⟩
  have T := Area.casesAt height_table (q := (setAll (clingBody ++ [(0x33, .set [1, 2]), (0x86, .set [0x59, 0x67]), (0xCE, .set [c.p.ram 0xCE]), (0x789, .set ticks)] ++ autoCells 5 1),
    [(0xCE, .set [c.p.ram 0xCE])])) (by unfold heightCases; exact List.mem_map.2 ⟨_, ups_mem h1 h2, rfl⟩) at_ fl (fit_setAll fun d hd => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with (hd | rfl | rfl | rfl | rfl) | hd
      · exact b d hd
      · dsimp only; rw [a5.2]; simpa [VS.mem] using (two p hp).2
      · dsimp only; rw [a5.1]; simpa [VS.mem] using (two p hp).1
      · exact one_mem rfl
      · simpa [VS.mem] using tick
      · exact auto d hd) m
  by_cases t0 : c.p.ram 0x789 = 0
  · have S := Area.casesAt goes_all (q := (clingPre sc p ys [0], (0x789, .set [0x18]) :: clingPost (onward p.1) 2))
      (by exact List.mem_flatMap.2 ⟨sc, hs, List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨ys, hy, rfl⟩⟩⟩) at_ fl (cling_pre b ks auto a5 y (by simp [t0])) m
    refine ((S.both T List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    rintro c' ⟨⟨a, q⟩, _, q'⟩
    have q : Known ((0x789, .set [0x18]) :: clingPost (onward p.1) 2) c'.p.ram := q
    exact ⟨a, a.same, one_of (l := [(0xCE, .set [c.p.ram 0xCE])]) q' (by simp), .inr ⟨t0, one_of q List.mem_cons_self, p, hp, a5, fun d hd => q d (List.mem_cons_of_mem _ hd)⟩⟩
  · have S := Area.casesAt stays_all (q := (clingPre sc p ys waits24, clingPost p.1 p.2))
      (by exact List.mem_flatMap.2 ⟨sc, hs, List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨ys, hy, rfl⟩⟩⟩) at_ fl (cling_pre b ks auto a5 y (waits_mem h.side t0)) m
    refine ((S.both T List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    rintro c' ⟨⟨a, q⟩, a', q'⟩
    exact ⟨a', a'.same, one_of (l := [(0xCE, .set [c.p.ram 0xCE])]) q' (by simp), .inl ⟨t0, a.same _ (by decide) (by unfold staysRanges goesRanges; decide), p, hp, a5, q⟩⟩

def clingJoint : Joint last where
  cut := clingCut
  eff := ClingStep
  need := Cling
  sound := by
    intro x c hpc hpre f n
    have hh := f.hold
    simp only [clingCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xB0E9 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : Known (autoCells 5 1) c.p.ram := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    refine (cling_run at_ fl f.mem auto n).mono fun c' ⟨a, s⟩ => ?_
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a fun d hd => ?_⟩, s, fun i hi => a.same i (by revert i; decide) (by unfold goesRanges; revert i; decide)⟩
    have post : ∃ x f, Known (clingPost x f) c'.p.ram := by
      rcases s.move with ⟨_, _, p, _, _, q⟩ | ⟨_, _, p, _, _, q⟩ <;> exact ⟨_, _, q⟩
    obtain ⟨x, f, q⟩ := post
    simp only [clingNew, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact q _ (by simp [clingPost])
    · dsimp only; rw [s.height]; exact up_fit (a := 0x45) (b := 0xA4) n.height.1 n.height.2
    · exact q _ (by simp [clingPost])
end

/-! ## The collision -/

/-- Behind his routine: on the pole, or 4 pixels past it. -/
structure Loosed (y : Ram) : Prop where
  body : Known clingHis y
  still : y 0x9F = 0 ∧ y 0x433 = 0
  place : (∃ p ∈ spots, At5 y p) ∨ At5 y (0x6B, 2)
  height : 0x45 ≤ y 0xCE ∧ y 0xCE ≤ 0xA4
  shot : ∃ sc ∈ allShots, Known sc y
  map : Known clearMap y

/-- **What the collision does at the pole.** -/
structure PoleFeet (y z : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges poleFeetRanges a = false → z a = y a
  engine : z 0x0E = 5
  lands : (∃ p ∈ spots, At5 y p ∧ Known (stillOn p.1 p.2) z ∧ z 0xCE = settled (y 0xCE)) ∨
    (At5 y (0x6B, 2) ∧ (∀ a, a < 0x800 → inRanges footRanges a = false → z a = y a) ∧ z 0x490 &&& 1 = 1 ∧ z 0xB5 = 1 ∧ z 0x9F = 0 ∧ z 0x433 = 0 ∧
      ((z 0x1D = 2 ∧ z 0xCE = y 0xCE ∧ y 0xCE < 0xA0) ∨ (z 0x1D = 0 ∧ z 0xCE = 0xA0 ∧ ¬ y 0xCE < 0xA0)))

theorem ranges_sub {v w : List (UInt16 × UInt16)} (h : (v.all w.contains) = true) {a : UInt16} (n : inRanges w a = false) : inRanges v a = false := by
  have n : ∀ d ∈ w, (d.1 ≤ a && a ≤ d.2) = false := by simpa [inRanges] using n
  have : ∀ d ∈ v, (d.1 ≤ a && a ≤ d.2) = false := fun d hd => n d (List.contains_iff_mem.1 (List.all_eq_true.1 h d hd))
  simpa [inRanges] using this

section
attribute [local irreducible] last clearMap poleFeetPre poleFeetHints ups allShots clingBody

theorem pole_feet_pre {sc : Cells} {p : UInt8 × UInt8} {ys : List UInt8} (h : Loosed r) (m : last.Mem r) (s : Known sc r) (auto : Known (autoCells 5 1) r) (a : At5 r p)
    (hy : r 0xCE ∈ ys) : ∀ d ∈ poleFeetPre sc p.1 p.2 ys, d.2.mem (r d.1) = true := by
  unfold poleFeetPre
  refine fit_setAll fun d hd => ?_
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with ((((rfl | rfl | rfl | rfl | rfl) | hd) | hd) | hd) | hd
  · exact one_mem a.2
  · exact one_mem a.1
  · simpa [VS.mem] using hy
  · exact one_mem h.still.1
  · exact one_mem h.still.2
  · exact cling_body h.body m d hd
  · exact s d hd
  · exact h.map d hd
  · exact auto d hd

theorem lower_of (h1 : 0x45 ≤ r 0xCE) (h2 : r 0xCE < 0xA0) : ∃ ys ∈ lowerAir, r 0xCE ∈ ys := by
  have h1 := UInt8.le_iff_toNat_le.1 h1; have h2 := UInt8.lt_iff_toNat_lt.1 h2
  simp only [UInt8.reduceToNat] at h1 h2
  by_cases c : (r 0xCE).toNat ≤ 0x7F
  · exact ⟨_, List.mem_cons_self .., ups_mem (by omega) c⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ups_mem (by omega) (by omega)⟩

theorem pole_feet_run {c : Plan.Core} (h : At 0xB15A 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram) (auto : Known (autoCells 5 1) c.p.ram) (f : Loosed c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 poleFeetRanges c.p.ram c' ∧ PoleFeet c.p.ram c'.p.ram := by
  have w1 : (poleAirRanges.all poleFeetRanges.contains) = true := by native_decide
  have w2 : (stayRanges.all poleFeetRanges.contains) = true := by native_decide
  have w3 : (footRanges.all poleFeetRanges.contains) = true := by native_decide
  have w4 : (stayRanges.all footRanges.contains) = true := by native_decide
  obtain ⟨sc, hs, ks⟩ := f.shot
  have low := UInt8.le_iff_toNat_le.1 f.height.2
  simp only [UInt8.reduceToNat] at low
  by_cases a : c.p.ram 0xCE < 0xA0
  · obtain ⟨ys, hy, y⟩ := lower_of f.height.1 a
    rcases f.place with ⟨p, hp, a5⟩ | a5
    · refine (Area.cases pole_air_all (q := (poleFeetPre sc p.1 p.2 ys, stillOn p.1 p.2)) (List.mem_flatMap.2 ⟨sc, hs, List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨ys, hy, rfl⟩⟩⟩)
        h fl (pole_feet_pre f m ks auto a5 y) m).mono fun c' ⟨x, q⟩ => ?_
      have q : Known (stillOn p.1 p.2) c'.p.ram := q
      have x' := across_wider x fun i _ n => ranges_sub w1 n
      exact ⟨x', x'.same, one_of q (by simp [stillOn]), .inl ⟨p, hp, a5, q, by rw [x.same _ (by decide) (by decide)]; unfold settled; rw [ite_eq_left a]⟩⟩
    · refine (Area.cases off_air_all (q := (poleFeetPre sc 0x6B 2 ys, openAir)) (List.mem_flatMap.2 ⟨sc, hs, List.mem_map.2 ⟨ys, hy, rfl⟩⟩)
        h fl (pole_feet_pre (p := (0x6B, 2)) f m ks auto a5 y) m).mono fun c' ⟨x, q⟩ => ?_
      have q : Known openAir c'.p.ram := q
      have x' := across_wider x fun i _ n => ranges_sub w2 n
      exact ⟨x', x'.same, one_of q (by simp [openAir]), .inr ⟨a5, fun i l n => x.same i l (ranges_sub w4 n), odd_of (q (0x490, odds) (by simp [openAir])),
        (x.same _ (by decide) (by decide)).trans (one_of f.body (by simp [clingHis])), (x.same _ (by decide) (by decide)).trans f.still.1, (x.same _ (by decide) (by decide)).trans f.still.2,
        .inl ⟨one_of q (by simp [openAir]), x.same _ (by decide) (by decide), a⟩⟩⟩
  · have a' := UInt8.le_iff_toNat_le.1 (UInt8.not_lt.1 a)
    simp only [UInt8.reduceToNat] at a'
    have y : c.p.ram 0xCE ∈ ups 0xA0 0xA4 := ups_mem a' low
    rcases f.place with ⟨p, hp, a5⟩ | a5
    · refine (Area.cases pole_block_all (q := (poleFeetPre sc p.1 p.2 (ups 0xA0 0xA4), (0xCE, .set [0xA0]) :: stillOn p.1 p.2)) (List.mem_flatMap.2 ⟨sc, hs, List.mem_map.2 ⟨p, hp, rfl⟩⟩)
        h fl (pole_feet_pre f m ks auto a5 y) m).mono fun c' ⟨x, q⟩ => ?_
      have q : Known ((0xCE, .set [0xA0]) :: stillOn p.1 p.2) c'.p.ram := q
      exact ⟨x, x.same, one_of q (by simp [stillOn]), .inl ⟨p, hp, a5, fun d hd => q d (List.mem_cons_of_mem _ hd), by
        unfold settled; rw [ite_eq_right a]; exact one_of q List.mem_cons_self⟩⟩
    · refine (Area.cases off_block_all (q := (poleFeetPre sc 0x6B 2 (ups 0xA0 0xA4), stoodAt 0xA0)) (List.mem_map.2 ⟨sc, hs, rfl⟩)
        h fl (pole_feet_pre (p := (0x6B, 2)) f m ks auto a5 y) m).mono fun c' ⟨x, q⟩ => ?_
      have q : Known (stoodAt 0xA0) c'.p.ram := q
      have x' := across_wider x fun i _ n => ranges_sub w3 n
      exact ⟨x', x'.same, one_of q (by simp [stoodAt]), .inr ⟨a5, x.same, odd_of (q (0x490, odds) (by simp [stoodAt])), one_of q (by simp [stoodAt]),
        one_of q (by simp [stoodAt]), one_of q (by simp [stoodAt]), .inr ⟨one_of q (by simp [stoodAt]), one_of q (by simp [stoodAt]), a⟩⟩⟩

theorem settled_ups {v : UInt8} (h1 : 0x45 ≤ v) (h2 : v ≤ 0xA4) : 0x45 ≤ settled v ∧ settled v ≤ 0xA0 := by unfold settled; split <;> constructor <;> bv_decide

theorem all_odds {v : UInt8} (o : v &&& 1 = 1) : odds.mem v = true := by
  have all : ∀ i : Fin 256, UInt8.ofNat i.val &&& 1 = 1 → odds.mem (UInt8.ofNat i.val) = true := by native_decide
  have a := all ⟨v.toNat, v.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at a
  exact a o

def poleFeetJoint : Joint last where
  cut := poleFeetCut
  eff := PoleFeet
  need := Loosed
  sound := by
    intro x c hpc hpre f n
    have hh := f.hold
    simp only [poleFeetCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xB15A 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : Known (autoCells 5 1) c.p.ram := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    refine (pole_feet_run at_ fl f.mem auto n).mono fun c' ⟨a, s⟩ => ?_
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a ?_⟩, s, fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
    have key : (c'.p.ram 0x1D ∈ ([0, 2, 3] : List UInt8)) ∧ (0x45 ≤ c'.p.ram 0xCE ∧ c'.p.ram 0xCE ≤ 0xA0) ∧ c'.p.ram 0xB5 = 1 ∧ c'.p.ram 0x490 &&& 1 = 1 := by
      have k := settled_ups n.height.1 n.height.2
      rcases s.lands with ⟨p, _, _, q, y⟩ | ⟨_, _, o, b, _, _, ⟨t, y, l⟩ | ⟨t, y, _⟩⟩
      · refine ⟨by rw [one_of q (a := 0x1D) (v := 3) (by simp [stillOn])]; decide, by rw [y]; exact k, one_of q (by simp [stillOn]), ?_⟩
        rw [one_of q (a := 0x490) (v := 0xFF) (by simp [stillOn])]; decide
      · exact ⟨by rw [t]; decide, by rw [y]; exact ⟨n.height.1, UInt8.le_of_lt l⟩, b, o⟩
      · exact ⟨by rw [t]; decide, by rw [y]; decide, b, o⟩
    obtain ⟨k1, k2, k3, k4⟩ := key
    intro d hd
    simp only [poleFeetNew, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_mem s.engine
    · simpa [VS.mem] using k1
    · exact up_fit (a := 0x45) (b := 0xA0) k2.1 k2.2
    · exact one_mem k3
    · exact all_odds k4
end

#print axioms clingJoint
#print axioms poleFeetJoint
end Smb.Level.Surface.Home
