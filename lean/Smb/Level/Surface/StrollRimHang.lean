import Smb.Level.Surface.StrollRimPoleTables
import Smb.Level.Surface.StrollRimPoleHead
import Smb.Level.Surface.StrollStairsHang
import Smb.Level.Surface.StrollHighBack

/-!
# On the pole behind the slide, with the screen's left edge from `$B68` to `$B6A`, counted

`rim_frame`: a frame on the pole. `rim_leg`: 24 moves of `$77F` behind the slide he still hangs there: one for the way over to `$C67`, and 23 while `$789` counts down.
`high_back_door`: with the slide 85. In the next frame he comes off, and `$746` goes up.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.Sweep (Aligned)
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)

variable {r e s x y z : Ram} {l : Nat}

/-! ## Where he is -/

/-- **He hangs on the pole**, on either side. -/
structure RimHang (l : Nat) (r : Ram) : Prop where
  engine : r 0x0E = 5
  task : r 0x746 = 0
  page : r 0x6D = 0x0C
  one : r 0xB5 = 1
  size : r 0x70B = 0
  area : r 0x74E = 1
  lock : r 0x723 ∈ locks
  screen : l ∈ rimEdges ∧ Known (heldEdge l) r
  height : 0x45 ≤ r 0xCE ∧ r 0xCE ≤ 0xA4
  state : r 0x1D = 3
  rest : r 0x57 = 0 ∧ r 0x705 = 0
  free : r 0x490 = 0xFD ∨ r 0x490 = 0xFF
  near : r 0x86 ≤ 0x6B
  world : World r
  sky : Known clearSky r

/-- The side he hangs on, with `t` in `$789` when his routine runs: on the left it is over, on the right it runs. -/
def RimSide (t : UInt8) (r : Ram) : Prop := (At5 r (0x59, 1) ∧ t = 0) ∨ (At5 r (0x67, 2) ∧ t ≠ 0 ∧ t ≤ 0x18)

/-- The cells of `RimHang` besides the world and the map, and the side he looks to. -/
def rimOwn : List UInt16 := [0x0E, 0x746, 0x6D, 0xB5, 0x70B, 0x723, 0x71A, 0x71B, 0x71C, 0x71D, 0xCE, 0x1D, 0x57, 0x705, 0x490, 0x86, 0x33]

theorem rim_one {l' : Nat} (h : l ∈ rimEdges ∧ Known (heldEdge l) r) (h' : l' ∈ rimEdges ∧ Known (heldEdge l') r) : l' = l := by
  have e := (edge_at h'.2).2.2.1.symm.trans (edge_at h.2).2.2.1
  have : ∀ a ∈ rimEdges, ∀ b ∈ rimEdges, a.toUInt8 = b.toUInt8 → a = b := by native_decide
  exact this _ h'.1 _ h.1 e

theorem rim_ups (h : 0x45 ≤ r 0xCE ∧ r 0xCE ≤ 0xA4) : ∃ ys ∈ rimYs, r 0xCE ∈ ys :=
  (by native_decide : ∀ v ∈ allBytes, 0x45 ≤ v ∧ v ≤ 0xA4 → ∃ ys ∈ rimYs, v ∈ ys) _ (Play.mem_allBytes _) h

section
attribute [local irreducible] last clearSky clearMap way loaderCells skyAt

theorem RimHang.same (h : RimHang l r) (k : ∀ a ∈ rimOwn, e a = r a) (w : ∀ a, a ∈ sceneCells ∨ a ∈ skyAt → e a = r a) : RimHang l e := by
  have k {a : UInt16} (m : a ∈ rimOwn) := k a m
  exact ⟨(k (by decide)).trans h.engine, (k (by decide)).trans h.task, (k (by decide)).trans h.page, (k (by decide)).trans h.one, (k (by decide)).trans h.size, (w _ (.inl area_in)).trans h.area,
    by rw [k (by decide)]; exact h.lock, ⟨h.screen.1, edge_same h.screen.2 fun a ha => k (by revert ha; revert a; decide)⟩, by rw [k (by decide)]; exact h.height, (k (by decide)).trans h.state,
    ⟨(k (by decide)).trans h.rest.1, (k (by decide)).trans h.rest.2⟩, by rw [k (by decide)]; exact h.free, by rw [k (by decide)]; exact h.near,
    h.world.same (fun a ha => w a (.inl ha)) (k (by decide)), fun d hd => by rw [w _ (.inr (sky_in d hd))]; exact h.sky d hd⟩

theorem RimHang.body (h : RimHang l r) : Known clingHis r := fun d hd => by
  simp only [clingHis, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem h.state
  · exact one_mem h.rest.1
  · exact one_mem h.rest.2
  · exact one_mem h.page
  · exact one_mem h.one
  · rcases h.free with f | f <;> (dsimp only; rw [f]; decide)
  · exact one_mem h.size
  · simpa [VS.mem] using h.lock
  · exact one_mem h.area

theorem RimHang.map (h : RimHang l r) : Known clearMap r := fun d hd => by
  have hd : d ∈ way ++ clearSky := by unfold clearMap at hd; exact hd
  exact (List.mem_append.1 hd).elim (h.world.way d) (h.sky d)

theorem rim_pre {p : UInt8 × UInt8} {ys ts : List UInt8} (h : RimHang l r) (m : last.Mem r) (auto : Known (autoCells 5 1) r) (a : At5 r p) (hy : r 0xCE ∈ ys) (ht : r 0x789 ∈ ts) :
    ∀ d ∈ rimPre l p ys ts, d.2.mem (r d.1) = true := by
  have b := cling_body h.body m
  unfold rimPre
  refine fit_setAll fun d hd => ?_
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with (((hd | rfl | rfl | rfl | rfl) | hd) | hd) | hd
  · exact b d hd
  · exact one_mem a.2
  · exact one_mem a.1
  · simpa [VS.mem] using hy
  · simpa [VS.mem] using ht
  · exact h.screen.2 d hd
  · exact h.map d hd
  · exact auto d hd

/-! ## His routine and the collision -/

/-- **He hangs at `$C67`**: `$789` is what it was, or begins anew when he has come over. -/
structure RimStep (x z : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges backRanges a = false → z a = x a
  hang : ∀ l, RimHang l x → RimSide (x 0x789) x → RimHang l z ∧ At5 z (0x67, 2) ∧ z 0x789 = if x 0x789 = 0 then 0x18 else x 0x789

theorem rim_hangs (h : RimHang l x) (k : ∀ a, a < 0x800 → inRanges backRanges a = false → z a = x a) (q : Known rimStill z) : RimHang l z ∧ At5 z (0x67, 2) := by
  have g {a : UInt16} {v : UInt8} (m : (a, VS.set [v]) ∈ stillOn 0x67 2) : z a = v := one_of q (List.mem_cons_of_mem _ m)
  have o {a : UInt16} (ha : a ∈ sceneCells ∨ a ∈ skyAt ∨ a ∈ stairsAt ∨ a ∈ ([0x70B, 0x723, 0x71A, 0x71B, 0x71C, 0x71D, 0x746] : List UInt16)) : z a = x a :=
    k a (stage_out a ha).1 (stage_out a ha).2.1
  have f {a : UInt16} (ha : a ∈ ([0x70B, 0x723, 0x71A, 0x71B, 0x71C, 0x71D, 0x746] : List UInt16)) : z a = x a := o (.inr (.inr (.inr ha)))
  have x86 : z 0x86 = 0x67 := g (by simp [stillOn])
  have cy : z 0xCE ∈ ups 0x45 0xA0 := by simpa [VS.mem] using q (0xCE, .set (ups 0x45 0xA0)) List.mem_cons_self
  have cy : 0x45 ≤ z 0xCE ∧ z 0xCE ≤ 0xA4 := (by native_decide : ∀ v ∈ ups 0x45 0xA0, 0x45 ≤ v ∧ v ≤ 0xA4) _ cy
  exact ⟨⟨g (by simp [stillOn]), (f (by decide)).trans h.task, g (by simp [stillOn]), g (by simp [stillOn]), (f (by decide)).trans h.size, (o (.inl area_in)).trans h.area, by rw [f (by decide)]; exact h.lock,
    ⟨h.screen.1, edge_same h.screen.2 fun a ha => f (by revert ha; revert a; decide)⟩, cy, g (by simp [stillOn]), ⟨g (by simp [stillOn]), g (by simp [stillOn])⟩, .inr (g (by simp [stillOn])),
    by rw [x86]; decide, h.world.near (fun a ha => o (.inl ha)) h.near (by rw [x86]; decide), fun d hd => by rw [o (.inr (.inl (sky_in d hd)))]; exact h.sky d hd⟩, x86, g (by simp [stillOn])⟩
end

section
attribute [local irreducible] last clearSky clearMap way loaderCells skyAt rimPre poleFeetHints

theorem rim_run {c : Plan.Core} (at_ : At 0xB0E9 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram) (auto : Known (autoCells 5 1) c.p.ram) (h : RimHang l c.p.ram)
    (side : RimSide (c.p.ram 0x789) c.p.ram) : Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 backRanges c.p.ram c' ∧ RimStep c.p.ram c'.p.ram ∧ Known rimStill c'.p.ram := by
  obtain ⟨ys, hys, hy⟩ := rim_ups h.height
  have step {c' : Plan.Core} (a : last.Across 0xB15D 0xF5 backRanges c.p.ram c') (q : Known rimStill c'.p.ram)
      (t : c'.p.ram 0x789 = if c.p.ram 0x789 = 0 then 0x18 else c.p.ram 0x789) : RimStep c.p.ram c'.p.ram :=
    ⟨a.same, fun l' h' _ => by obtain ⟨u, v⟩ := rim_hangs h' a.same q; exact ⟨u, v, t⟩⟩
  rcases side with ⟨a5, t0⟩ | ⟨a5, t0, le⟩
  · refine (Area.cases over_rim (q := (rimPre l (0x59, 1) ys [0], (0x789, .set [0x18]) :: rimStill)) (List.mem_flatMap.2 ⟨l, h.screen.1, List.mem_map.2 ⟨ys, hys, rfl⟩⟩) at_ fl
      (rim_pre h m auto a5 hy (List.mem_singleton.2 t0)) m).mono fun c' ⟨a, q⟩ => ?_
    have q : Known ((0x789, .set [0x18]) :: rimStill) c'.p.ram := q
    have q' : Known rimStill c'.p.ram := fun d hd => q d (List.mem_cons_of_mem _ hd)
    exact ⟨a, step a q' (by rw [ite_eq_left t0]; exact one_of q List.mem_cons_self), q'⟩
  · refine (Area.cases stays_rim (q := (rimPre l (0x67, 2) ys waits24, rimStill)) (List.mem_flatMap.2 ⟨l, h.screen.1, List.mem_map.2 ⟨ys, hys, rfl⟩⟩) at_ fl
      (rim_pre h m auto a5 hy (waits_mem le t0)) m).mono fun c' ⟨a, q⟩ => ?_
    have a' : last.Across 0xB15D 0xF5 backRanges c.p.ram c' := ⟨a.here, a.flags, a.mem, fun i li ni => a.same i li (stays_back_wide ni)⟩
    exact ⟨a', step a' q (by rw [ite_eq_right t0]; exact a.same _ (by decide) (by decide)), q⟩

/-- **His routine and the collision**, `$B0E9` to `$B15D`. -/
def rimJoint : Joint last where
  cut := rimCut
  eff := RimStep
  need r := ∃ l, RimHang l r ∧ RimSide (r 0x789) r
  sound := by
    rintro x c hpc hpre f ⟨l, h, side⟩
    have hh := f.hold
    simp only [rimCut, clingCut, Bool.and_eq_true] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have h1 : x.s = 0xF5 := by simpa using h1
    have at_ : At 0xB0E9 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : Known (autoCells 5 1) c.p.ram := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    refine (rim_run at_ fl f.mem auto h side).mono fun c' ⟨a, st, q⟩ => ?_
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a fun d hd => ?_⟩, st, fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
    have g {a : UInt16} {v : UInt8} (m : (a, VS.set [v]) ∈ stillOn 0x67 2) : c'.p.ram a = v := one_of q (List.mem_cons_of_mem _ m)
    simp only [rimNew, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_mem (g (by simp [stillOn]))
    · exact one_mem (g (by simp [stillOn]))
    · exact q _ List.mem_cons_self
    · exact one_mem (g (by simp [stillOn]))
    · exact odds_mem (by rw [g (a := 0x490) (v := 0xFF) (by simp [stillOn])]; decide)
end

/-! ## The frame -/

def rimHeadJs : List (Station last) := [(.must, pauseJoint last last_limits, poleHead5), (.gate, masterJ, poleHead5), (.must, rimJoint, polePast5)]

theorem rim_kinds : last.Kinds poleWatch5 stClear (0xAEF6, lastClear) poleHead5 rimHeadJs clearTail clearTailJs where
  start := pole5_start
  gate := ⟨_, pole5_gate⟩
  head := ⟨_, rim_head⟩
  tail := ⟨_, clear_tail⟩
  within := pole5_within
  ext := Area.routine last_loader
  low := last_low

/-- **What a frame does**: it is paused, or his clocks go on and he hangs at `$C67`. -/
inductive RimOn (l : Nat) (r e : Ram) : Prop
  | paused : (∀ a ∈ ([0x747, 0x77F, 0x759, 0x789, 0x86, 0x33] : List UInt16), e a = r a) → RimHang l e → RimOn l r e
  | moved : MasterTick r e → e 0x759 = r 0x759 → RimHang l e → At5 e (0x67, 2) → (e 0x789 = if sideOf r = 0 then 0x18 else sideOf r) → RimOn l r e

theorem rim_in_pole : ∀ a ∈ rimOwn, a ≠ 0x746 → a ∈ poleAll := by decide

section
attribute [local irreducible] last clearSky clearMap way loaderCells skyAt

/-- In front of his routine. -/
theorem RimHang.down (h : RimHang l r) (side : RimSide (sideOf r) r) (d : FreeDown poleHead5 r x) : RimHang l x ∧ RimSide (x 0x789) x ∧ x 0x789 = sideOf r := by
  have own : ∀ a ∈ rimOwn, x a = r a := fun a ha => by
    have c : ∀ a ∈ rimOwn, inRanges masterRanges a = false := by decide
    by_cases t : a = 0x746
    · rw [t]; exact d.same _ (by decide) (by decide) (by decide)
    · have k := pole_cells a (rim_in_pole a ha t)
      exact d.same a k.1 k.2.2.1 (c a ha)
  have clock : x 0x789 = sideOf r := by
    unfold sideOf
    rcases d.side with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [ite_eq_left a]; exact c
    · rw [ite_eq_right (by intro t; revert a t; generalize r 0x747 = u; intro a t; bv_decide)]; exact c
  refine ⟨h.same own fun a ha => d.same a (pole_scene a ha).1 (pole_scene a ha).2.2.1 (pole_scene a ha).2.2.2.1, ?_, clock⟩
  rw [clock]; unfold RimSide At5
  rw [own 0x86 (by decide), own 0x33 (by decide)]; exact side

theorem rim_through (t : Trip false true poleHead5 (effs2 rimHeadJs) r s) : ∃ x z, FreeDown poleHead5 r x ∧ RimStep x z ∧ polePast5.Still z s := by
  obtain ⟨a, b, s1, k, t⟩ := t.must
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s2, down, t⟩
  · cases t.1
  · cases t.2.1
  obtain ⟨x, z, s3, st, t⟩ := t.must
  exact ⟨x, z, .of pole5_watches (s1.trans s2) down s3, st, t.2⟩

theorem rim_halt (t : Trip true false poleHead5 (effs2 rimHeadJs) r e) : poleHead5.Still r e := by
  obtain ⟨a, b, s, k, t⟩ := t.must
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s', down, t⟩
  · cases t.1
  · exact s.trans t.2.2
  obtain ⟨x, y, s3, _, t⟩ := t.must
  cases t.1

/-- **One frame on the pole.** -/
theorem rim_frame {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (h : RimHang l c.p.ram) (side : RimSide (sideOf c.p.ram) c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ RimOn l c.p.ram r) c' := by
  have needs : Needs2 poleHead5 rimHeadJs c.p.ram := by
    refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
    have e : b = a := e
    subst e
    refine ⟨fun e => (by cases e), fun p s' => ⟨trivial, fun d down => ?_⟩⟩
    refine ⟨fun e => (by cases e), fun x s3 => ⟨⟨l, ?_⟩, fun _ _ => trivial⟩⟩
    obtain ⟨a, b, _⟩ := h.down side (.of pole5_watches (s.trans s') down s3)
    exact ⟨a, b⟩
  -- behind the first half
  have half {s : Ram} (t : Trip false true poleHead5 (effs2 rimHeadJs) c.p.ram s) : ∃ x z, FreeDown poleHead5 c.p.ram x ∧ RimStep x z ∧ polePast5.Still z s ∧ RimHang l z ∧ At5 z (0x67, 2) ∧
      (z 0x789 = if sideOf c.p.ram = 0 then 0x18 else sideOf c.p.ram) ∧ World s ∧ Known clearSky s := by
    obtain ⟨x, z, d, st, s2⟩ := rim_through t
    obtain ⟨hx, sx, tx⟩ := h.down side d
    obtain ⟨hz, az, tz⟩ := st.hang l hx sx
    have o {a : UInt16} (ha : a ∈ sceneCells ∨ a ∈ skyAt) : s a = z a := s2.1 a (pole_scene a ha).2.1
    exact ⟨x, z, d, st, s2, hz, az, by rw [tz, tx], hz.world.same (fun a ha => o (.inl ha)) (s2.1 _ (pole_cells 0x86 (by decide)).2.1), fun d hd => by rw [o (.inr (sky_in d hd))]; exact hz.sky d hd⟩
  have x := rim_kinds.route he (fun d hd => ?_) needs fun s _ _ t => ?_
  rotate_left
  · rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · simp only [stStroll, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | hd | rfl | rfl
        · exact one_mem h.engine
        · exact coins d hd
        · exact one_mem h.size
        · exact one_mem h.task
      · exact h.world.idle d hd
    · exact h.map d hd
  · obtain ⟨_, _, _, _, _, _, _, _, w, _⟩ := half t
    refine ⟨fun e => (by cases e), fun a st => ⟨?_, fun _ _ => trivial⟩⟩
    exact w.count.keep (fun a ha => st.1 a (clear_kept.2.2 _ (List.mem_append_left _ (List.mem_append_right _ ha)))) (st.1 _ (clear_kept.2.2 _ (by simp [wayHeld])))
      (st.1 _ (clear_kept.1 _ (by decide)).1)
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  refine ⟨n1, { e with ram := ⟨e.ram.1, ?_⟩ }⟩
  rcases e.ram.2 with t | ⟨s1, k, t, t'⟩
  · have st := (rim_halt t).1
    refine .paused (fun a ha => st a (by revert ha; revert a; decide)) (h.same (fun a ha => ?_) fun a ha => st a (pole_scene a ha).1)
    by_cases t : a = 0x746
    · rw [t]; exact st _ (by decide)
    · exact st a (pole_cells a (rim_in_pole a ha t)).1
  · obtain ⟨x, z, d, st, s2, hz, az, tz, w, m⟩ := half t
    obtain ⟨held, we, me⟩ := clear_keeps w m t'
    have lock := tail_lock t'
    have all : ∀ a ∈ poleAll, c'.p.ram a = z a := fun a ha => by
      obtain ⟨_, c2, _, c4⟩ := pole_cells a ha
      refine Eq.trans ?_ (s2.1 a c2)
      rcases c4 with c | c | rfl
      · exact held a (.inl c)
      · exact held a (.inr c)
      · exact lock
    have clock {a : UInt16} (ha : a ∈ ([0x747, 0x77F, 0x759] : List UInt16)) : c'.p.ram a = x a := by
      have c : ∀ a ∈ ([0x747, 0x77F, 0x759] : List UInt16), a ∈ poleAll ∧ a < 0x800 ∧ inRanges backRanges a = false := by decide
      obtain ⟨c1, c2, c3⟩ := c a ha
      exact (all a c1).trans (st.same a c2 c3)
    have tick : MasterTick c.p.ram c'.p.ram := by
      have k7 := clock (a := 0x747) (by decide); have k9 := clock (a := 0x77F) (by decide)
      cases d.tick with
      | runs h1 h2 h3 => exact .runs h1 (k7.trans h2) (k9.trans h3)
      | stands h1 h2 h3 => exact .stands h1 (k7.trans h2) (k9.trans h3)
    have o {a : UInt16} (ha : a ∈ rimOwn) (n : a ≠ 0x746) : c'.p.ram a = z a := all a (rim_in_pole a ha n)
    have task : c'.p.ram 0x746 = 0 := (held _ (.inr (by decide))).trans (clear_knows k)
    refine .moved tick ((clock (by decide)).trans (d.same _ (by decide) (by decide) (by decide))) ?_ ⟨(o (by decide) (by decide)).trans az.1, (o (by decide) (by decide)).trans az.2⟩
      ((all _ (by decide)).trans tz)
    exact ⟨(o (by decide) (by decide)).trans hz.engine, task, (o (by decide) (by decide)).trans hz.page, (o (by decide) (by decide)).trans hz.one, (o (by decide) (by decide)).trans hz.size,
      (last_size e.ram.1.mem).2.2, by rw [o (by decide) (by decide)]; exact hz.lock, ⟨hz.screen.1, edge_same hz.screen.2 fun a ha => o (by revert ha; revert a; decide) (by revert ha; revert a; decide)⟩,
      by rw [o (by decide) (by decide)]; exact hz.height, (o (by decide) (by decide)).trans hz.state, ⟨(o (by decide) (by decide)).trans hz.rest.1, (o (by decide) (by decide)).trans hz.rest.2⟩,
      by rw [o (by decide) (by decide)]; exact hz.free, by rw [o (by decide) (by decide)]; exact hz.near, we, me⟩
end

/-! ## The leg -/

/-- `i` moves of `$77F` behind the slide. -/
structure RimAt (l i : Nat) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  untouched : Untouched c.p.ram
  up : c.p.ram 0x759 = 0
  free : c.p.ram 0x747 = 0
  hang : RimHang l c.p.ram
  side : (i = 0 ∧ At5 c.p.ram (0x59, 1) ∧ c.p.ram 0x789 = 0) ∨ (1 ≤ i ∧ At5 c.p.ram (0x67, 2) ∧ (c.p.ram 0x789).toNat = 25 - i)

theorem RimAt.door {c : Plan.Core} {i : Nat} (h : RimAt l i c) : Unit.Door c := ⟨h.entry, h.aligned, h.up, h.hang.engine, h.free, h.untouched⟩

section
attribute [local irreducible] last poleMap way loaderCells highRows slidMap sizes counts locks heights slidStays clearSky farSky

theorem RimAt.next {i : Nat} (hi : i < 24) {c : Plan.Core} (h : RimAt l i c) {N E q : Nat} (ph : Phased N E q c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ count c'.p.ram = count c.p.ram ∧
      ((RimAt l i c' ∧ Phased N E (q + 1) c'.p.ram) ∨ (RimAt l (i + 1) c' ∧ Phased (N + 1) E (q + 1) c'.p.ram)) := by
  have en := Area.ending_entry last_fits h.entry h.untouched.timer.toTimed
  have coins : Known slotCells c.p.ram := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact slotBound_mem.2 ((clock_mem (passing_mem.1 en.ram.mem)).slots a ha)
  have so : (sideOf c.p.ram).toNat = (c.p.ram 0x789).toNat - 1 := by
    unfold sideOf; rw [h.free, ite_eq_left (by decide)]; exact lower_nat _ (Play.mem_allBytes _)
  have z0 : (0 : UInt8).toNat = 0 := rfl
  have side : RimSide (sideOf c.p.ram) c.p.ram := by
    rcases h.side with ⟨_, a, t⟩ | ⟨_, a, t⟩
    · exact .inl ⟨a, UInt8.toNat_inj.1 (by rw [so, t, z0])⟩
    · refine .inr ⟨a, fun z => ?_, UInt8.le_iff_toNat_le.2 (show _ ≤ 24 by omega)⟩
      rw [z] at so; omega
  have x := rim_frame h.entry coins h.hang side
  have v := Unit.Area.walks last_fits h.entry h.untouched h.free h.hang.engine ph.small
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  obtain ⟨_, ⟨st, _⟩ | o⟩ := v.2 n c' t
  rotate_left
  · exact (o.ram.task_ne e.ram.1.mem.base.2.1).elim
  have e' : Entry last.Between c' := { e with ram := e.ram.1 }
  have al : Aligned c' := e'.aligned x.1 t (by simpa [VS.mem] using VS.sub_sound last_flags (e.ram.1.mem.glob 0x1FD))
  refine ⟨n1, Unit.count_of st.digits, ?_⟩
  cases e.ram.2 with
  | paused k s =>
    obtain ⟨m, h1, h2, h3⟩ := ph
    refine .inl ⟨⟨e', al, st.untouched s.task, (k _ (by decide)).trans h.up, (k _ (by decide)).trans h.free, s, ?_⟩, m, h1, by omega, (k _ (by decide)).trans h3⟩
    unfold At5; rw [k 0x86 (by decide), k 0x33 (by decide), k 0x789 (by decide)]; exact h.side
  | moved tick up s a t =>
    obtain ⟨z7, p7⟩ := tick.of_zero h.free
    refine .inr ⟨⟨e', al, st.untouched s.task, up.trans h.up, z7, s, .inr ⟨by omega, a, ?_⟩⟩, (ph.moved (r' := c'.p.ram) (by rw [p7, phaseTick_eq ph.small]) 0).mono (by omega) (by omega)⟩
    rcases h.side with ⟨rfl, _, t0⟩ | ⟨_, _, t0⟩
    · rw [t, ite_eq_left (UInt8.toNat_inj.1 (by rw [so, t0, z0]))]; rfl
    · rw [t, ite_eq_right fun z => by rw [z] at so; omega]; omega

/-- **24 moves of `$77F` behind the slide he still hangs on the pole.** -/
theorem rim_leg (l N E m : Nat) : Leg oneOne 1910 (fun q c => RimAt l 0 c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + 24) E q c.p.ram := by
  refine Leg.of_inv (fun q c => ∃ i, i < 24 ∧ RimAt l i c ∧ m ≤ count c.p.ram ∧ Phased (N + i) E q c.p.ram)
    (fun q c h => ⟨0, by decide, h⟩) (fun q c _ ⟨i, hi, h, _, ph⟩ => (h.next hi ph).1) ?_
  rintro q c n c' _ ⟨i, hi, h, hk, ph⟩ t _
  obtain ⟨rfl, ct, ⟨h', ph'⟩ | ⟨h', ph'⟩⟩ := (h.next hi ph).2 n c' t
  · exact .inl ⟨i, hi, h', by rw [ct]; exact hk, ph'⟩
  · by_cases g : i + 1 < 24
    · exact .inl ⟨i + 1, g, h', by rw [ct]; exact hk, ph'⟩
    · exact .inr ⟨h'.door, by rw [ct]; exact hk, ph'.mono (by omega) (by omega)⟩

/-! ## From the grab -/

theorem rim_edge_c (a : HC) (e : a.R = a.L + 255) (lo : 0xB68 ≤ a.L) (hi : a.L ≤ 0xB6A) : a.lp = 0x0B ∧ a.rp = 0x0C ∧ 0x68 ≤ a.lx ∧ a.lx ≤ 0x6A ∧ a.rx = a.lx - 1 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [HC.L, HC.R, Smb.Bound.SpeedLink.pos16] at *
  bv_decide

theorem rim_edges (e : (hc r).R = (hc r).L + 255) (lo : 0xB68 ≤ (hc r).L) (hi : (hc r).L ≤ 0xB6A) : ∃ l, l ∈ rimEdges ∧ Known (heldEdge l) r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := rim_edge_c _ e lo hi
  have all : ∀ u ∈ allBytes, 0x68 ≤ u → u ≤ 0x6A → u.toNat ∈ rimEdges ∧ u.toNat.toUInt8 = u ∧ (u.toNat - 1).toUInt8 = u - 1 := by native_decide
  obtain ⟨a, b, c⟩ := all _ (Play.mem_allBytes (r 0x71C)) h3 h4
  refine ⟨_, a, fun d hd => ?_⟩
  simp only [heldEdge, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact one_mem h1
  · exact one_mem h2
  · exact one_mem b.symm
  · exact one_mem (Eq.trans h5 c.symm)

/-- Behind the slide the count begins. -/
theorem SlipEnd.rim {lo hi : UInt16} {y : UInt8} {c : Plan.Core} (h1 : 0xB68 ≤ lo) (h2 : hi ≤ 0xB6A) (hy : 0x08 ≤ y) (h : SlipEnd lo hi y c) : ∃ l, RimAt l 0 c := by
  have on := h.at_.state.on
  have calm := h.at_.state.calm
  have o {a : UInt16} {v : UInt8} (m : (a, VS.set [v]) ∈ slipHis) : c.p.ram a = v := one_of on.body m
  obtain ⟨l, hl, e⟩ := rim_edges h.by_.edge (UInt16.le_trans h1 h.by_.screen.1) (UInt16.le_trans h.by_.screen.2 h2)
  have lk : c.p.ram 0x723 ∈ locks := by simpa [VS.mem] using h.body (0x723, .set locks) (by simp [clingHis])
  have fr : c.p.ram 0x490 = 0xFD ∨ c.p.ram 0x490 = 0xFF := by simpa [VS.mem] using on.body (0x490, .set [0xFD, 0xFF]) (by simp [slipHis])
  have x59 : c.p.ram 0x86 = 0x59 := o (by simp [slipHis])
  exact ⟨l, h.at_.entry, h.at_.aligned, h.at_.untouched, h.by_.up, one_of calm (by simp),
    ⟨h.engine, one_of calm (by simp), o (by simp [slipHis]), o (by simp [slipHis]), one_of calm (by simp), o (by simp [slipHis]), lk, ⟨hl, e⟩, h.tall hy, o (by simp [slipHis]),
      ⟨o (by simp [slipHis]), o (by simp [slipHis])⟩, fr, by rw [x59]; decide, on.world, on.sky⟩, .inl ⟨rfl, ⟨x59, o (by simp [slipHis])⟩, h.side⟩⟩
end

/-- A high grab with the screen's left edge from `$B68` to `$B6A`. -/
def HighBack (c : Plan.Core) : Prop := ∃ y, HighAny 0xB68 0xB6A y c

/-- **From there: 85 moves of `$77F`**, 61 for the slide and 24 on the pole behind it. -/
theorem high_back_door (N E m : Nat) : Leg oneOne 1910 (fun q c => HighBack c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + 85) E q c.p.ram := by
  rintro q₀ c₀ ⟨⟨y, h⟩, h2⟩
  have hy := h.span.1
  have a := (slip_leg (by decide) (by decide) y N E m (lo := 0xB68) (hi := 0xB6A)).mono (fun _ _ h => h)
    (E' := fun q c => (SlipEnd 0xB68 0xB6A y c ∧ m ≤ count c.p.ram ∧ Phased (N + 61) E q c.p.ram) ∨ (Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + 85) E q c.p.ram)) fun _ _ _ h => .inl h
  refine (a.comp ?_) q₀ c₀ ⟨h, h2⟩
  rintro q c ⟨g, g2⟩
  obtain ⟨l, t⟩ := g.rim (by decide) (by decide) hy
  exact rim_leg l (N + 61) E m q c ⟨t, g2⟩

#print axioms high_back_door
end Smb.Level.Surface.Home
