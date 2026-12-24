import Smb.Level.Surface.StrollHeldJoint
import Smb.Level.Surface.StrollHeldHead
import Smb.Level.Surface.CastleHigh

/-!
# Held at the pole by the screen: every frame keeps it

`held_frame`: with the screen's left edge from `$B6B` to `$B7B`, the scroll locked and `$0E` = 5, a frame leaves him `Held` with the same edge, `$746` = 0 included. His size and
`$747` are free. `held_leg`: so it is any number of moves of `$77F` later.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.Sweep (Aligned)
open Map (Known)

variable {r e s x y z : Ram} {l : Nat}

/-! ## The stations -/

def heldHeadJs : List (Station last) :=
  [(.must, pauseJoint last last_limits, poleHead5), (.gate, masterJ, poleHead5), (.must, heldJoint, polePast5), (.must, heldFeetJoint, polePast5)]

theorem held_kinds : last.Kinds poleWatch5 stClear (0xAEF6, lastClear) poleHead5 heldHeadJs clearTail clearTailJs where
  start := pole5_start
  gate := ⟨_, pole5_gate⟩
  head := ⟨_, held_head⟩
  tail := ⟨_, clear_tail⟩
  within := pole5_within
  ext := Area.routine last_loader
  low := last_low

/-- **What a frame does**: it is paused, or his clocks go on; he is held as before. -/
inductive HeldOn (l : Nat) (r e : Ram) : Prop
  | paused : (∀ a ∈ ([0x747, 0x77F, 0x759] : List UInt16), e a = r a) → Held l e → HeldOn l r e
  | moved : MasterTick r e → e 0x759 = r 0x759 → Held l e → HeldOn l r e

theorem held_in_pole : ∀ a ∈ heldOwn, a ≠ 0x746 → a ∈ poleAll := by decide

section
attribute [local irreducible] last clearSky clearMap way loaderCells skyAt

/-- In front of his routine. -/
theorem Held.down (h : Held l r) (d : FreeDown poleHead5 r x) : Held l x := by
  have side : x 0x789 ≤ 0x18 := by
    rcases d.side with ⟨_, _, c⟩ | ⟨_, _, c⟩ <;> rw [c]
    · exact lower_le h.side
    · exact h.side
  refine h.same (fun a ha => ?_) (fun a ha => d.same a (pole_scene a ha).1 (pole_scene a ha).2.2.1 (pole_scene a ha).2.2.2.1) side
  have c : ∀ a ∈ heldOwn, inRanges masterRanges a = false := by decide
  by_cases t : a = 0x746
  · rw [t]; exact d.same _ (by decide) (by decide) (by decide)
  · have k := pole_cells a (held_in_pole a ha t)
    exact d.same a k.1 k.2.2.1 (c a ha)

theorem Behind.same (h : Behind l y) (k : polePast5.Still y z) : Behind l z := by
  have o {a : UInt16} (m : a ∈ polePast5.held) : z a = y a := k.1 a m
  refine ⟨(o (by decide)).trans h.page, (o (by decide)).trans h.one, (o (by decide)).trans h.size, by rw [o (by decide)]; exact h.lock,
    ⟨h.screen.1, edge_same h.screen.2 fun a ha => o (by revert ha; revert a; decide)⟩, by rw [o (by decide)]; exact h.state, by rw [o (by decide)]; exact h.face, by rw [o (by decide)]; exact h.pace,
    (o (by decide)).trans h.plat, ?_, by rw [o (by decide)]; exact h.height, by rw [o (by decide)]; exact h.side, ?_,
    h.world.same (fun a ha => o (pole_scene a (.inl ha)).2.1) (o (by decide)), fun d hd => by rw [o (pole_scene _ (.inr (sky_in d hd))).2.1]; exact h.sky d hd⟩
  · rw [o (a := 0x9F) (by decide), o (a := 0x433) (by decide), o (a := 0x70A) (by decide)]; exact h.fall
  · rw [o (a := 0x86) (by decide), o (a := 0x33) (by decide)]; exact h.spot

theorem held_through (t : Trip false true poleHead5 (effs2 heldHeadJs) r s) : ∃ x y y' z, FreeDown poleHead5 r x ∧ HeldStep x y ∧ polePast5.Still y y' ∧
    (∀ l, Behind l y' → HeldFeet l y' z) ∧ polePast5.Still z s := by
  obtain ⟨a, b, s1, k, t⟩ := t.must
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s2, down, t⟩
  · cases t.1
  · cases t.2.1
  obtain ⟨x, y, s3, st, t⟩ := t.must
  obtain ⟨y', z, s4, feet, t⟩ := t.must
  exact ⟨x, y, y', z, .of pole5_watches (s1.trans s2) down s3, st, s4, feet, t.2⟩

theorem held_halt (t : Trip true false poleHead5 (effs2 heldHeadJs) r e) : poleHead5.Still r e := by
  obtain ⟨a, b, s, k, t⟩ := t.must
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s', down, t⟩
  · cases t.1
  · exact s.trans t.2.2
  obtain ⟨x, y, s3, _, t⟩ := t.must
  obtain ⟨p, z, s4, _, t⟩ := t.must
  cases t.1

/-- The world behind the collision. -/
theorem HeldFeet.scene (f : HeldFeet l y z) (h : Behind l y) (k : polePast5.Still z s) : World s ∧ Known clearSky s := by
  have o {a : UInt16} (ha : a ∈ sceneCells ∨ a ∈ skyAt) : s a = y a := by
    obtain ⟨_, c2, c3, _, _, c6⟩ := pole_scene a ha
    exact (k.1 a c2).trans (f.same a c3 c6)
  have s86 : s 0x86 ≤ 0x6B := by
    rw [k.1 _ (by decide)]
    rcases f.lands with ⟨p, hp, q⟩ | ⟨_, same, _⟩
    · rw [one_of q (a := 0x86) (v := p.1) (by simp [stillOn])]; exact (spots_go _ hp).2.2.2.1
    · rw [same _ (by decide) (by decide)]; exact UInt8.le_trans h.near.2 (by decide)
  exact ⟨h.world.near (fun a ha => o (.inl ha)) (UInt8.le_trans h.near.2 (by decide)) s86, fun d hd => by rw [o (.inr (sky_in d hd))]; exact h.sky d hd⟩

/-- At the end of the frame he is held as before. -/
theorem HeldFeet.held (f : HeldFeet l y z) (h : Behind l y) (m : last.Mem e) (k : ∀ a ∈ poleAll, e a = z a) (task : e 0x746 = 0) (w : World e) (sky : Known clearSky e) : Held l e := by
  have o {a : UInt16} (ha : a ∈ poleAll) : e a = z a := k a ha
  have free {a : UInt16} (ha : a ∈ ([0x70B, 0x71A, 0x71B, 0x71C, 0x71D, 0x723, 0x789] : List UInt16)) : e a = y a := by
    have c : ∀ a ∈ ([0x70B, 0x71A, 0x71B, 0x71C, 0x71D, 0x723, 0x789] : List UInt16), a ∈ poleAll ∧ a < 0x800 ∧ inRanges poleFeetRanges a = false := by decide
    obtain ⟨c1, c2, c3⟩ := c a ha
    exact (o c1).trans (f.same a c2 c3)
  have ce : e 0xCE = z 0xCE := o (by decide)
  have mk (page : e 0x6D = 0x0C) (one : e 0xB5 = 1) (way_ : Clasp l e ∨ Slack l e) : Held l e :=
    ⟨(o (by decide)).trans f.engine, task, page, one, (free (by decide)).trans h.size, (last_size m).2.2, by rw [free (by decide)]; exact h.lock,
      ⟨h.screen.1, edge_same h.screen.2 fun a ha => free (by revert ha; revert a; decide)⟩, by rw [ce]; exact ⟨f.height.1, UInt8.le_trans f.height.2 (by decide)⟩,
      by rw [free (by decide)]; exact h.side, w, sky, way_⟩
  rcases f.lands with ⟨p, hp, q⟩ | ⟨h5, same, odd, one, land⟩
  · exact mk ((o (by decide)).trans (one_of q (by simp [stillOn]))) ((o (by decide)).trans (one_of q (by simp [stillOn])))
      (.inl ⟨(o (by decide)).trans (one_of q (by simp [stillOn])), ⟨(o (by decide)).trans (one_of q (by simp [stillOn])), (o (by decide)).trans (one_of q (by simp [stillOn]))⟩,
        .inr ((o (by decide)).trans (one_of q (by simp [stillOn]))), p, hp, (o (by decide)).trans (one_of q (by simp [stillOn])), (o (by decide)).trans (one_of q (by simp [stillOn]))⟩)
  · have his {a : UInt16} (ha : a ∈ ([0x6D, 0x57, 0x33, 0x86, 0x3A1, 0x70A] : List UInt16)) : e a = y a := by
      have c : ∀ a ∈ ([0x6D, 0x57, 0x33, 0x86, 0x3A1, 0x70A] : List UInt16), a ∈ poleAll ∧ a < 0x800 ∧ inRanges footRanges a = false := by decide
      obtain ⟨c1, c2, c3⟩ := c a ha
      exact (o c1).trans (same a c2 c3)
    have e1 : e 0x1D = z 0x1D := o (by decide)
    have e9 : e 0x9F = z 0x9F := o (by decide)
    have e4 : e 0x433 = z 0x433 := o (by decide)
    refine mk ((his (by decide)).trans h.page) ((o (by decide)).trans one) (.inr ⟨?_, by rw [his (by decide)]; exact h.pace, by rw [his (by decide)]; exact h.face, by rw [o (by decide)]; exact odd,
      (his (by decide)).trans h.plat, ?_, by rw [ce]; exact f.height.2, ?_, by rw [his (by decide)]; exact ⟨h5, h.spot.2⟩⟩)
    · rw [e1]; rcases land with ⟨t, _⟩ | ⟨t, _⟩ <;> rw [t] <;> simp
    · rw [e9, e4, his (a := 0x70A) (by decide)]
      rcases land with ⟨_, _, a, b, _⟩ | ⟨_, _, a, b⟩ <;> rw [a, b]
      · exact h.fall
      · exact (gentle_rest h.fall).1
    · rw [ce, e9]
      rcases land with ⟨_, a, _, _, b⟩ | ⟨_, _, a, _⟩
      · rw [a]; intro t; rw [t] at b; exact absurd b (by decide)
      · exact fun _ => a

/-- **One frame keeps it.** -/
theorem held_frame {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (h : Held l c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ HeldOn l c.p.ram r) c' := by
  have needs : Needs2 poleHead5 heldHeadJs c.p.ram := by
    refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
    have e : b = a := e
    subst e
    refine ⟨fun e => (by cases e), fun p s' => ⟨trivial, fun d down => ?_⟩⟩
    refine ⟨fun e => (by cases e), fun x s3 => ⟨⟨l, h.down (.of pole5_watches (s.trans s') down s3)⟩, fun y w => ⟨fun e => (by cases e), fun p s4 => ⟨⟨l, ?_⟩, fun _ _ => trivial⟩⟩⟩⟩
    have w : HeldStep x y := w
    exact (w.goes l (h.down (.of pole5_watches (s.trans s') down s3))).same s4
  have x := held_kinds.route he (fun d hd => ?_) needs fun s _ _ t => ?_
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
    · have hd : d ∈ way ++ clearSky := by unfold clearMap at hd; exact hd
      exact (List.mem_append.1 hd).elim (h.world.way d) (h.sky d)
  · obtain ⟨x, y, y', z, d, st, s4, feet, s5⟩ := held_through t
    have b := (st.goes l (h.down d)).same s4
    have w := ((feet l b).scene b s5).1
    refine ⟨fun e => (by cases e), fun a st => ⟨?_, fun _ _ => trivial⟩⟩
    exact w.count.keep (fun a ha => st.1 a (clear_kept.2.2 _ (List.mem_append_left _ (List.mem_append_right _ ha)))) (st.1 _ (clear_kept.2.2 _ (by simp [wayHeld])))
      (st.1 _ (clear_kept.1 _ (by decide)).1)
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  refine ⟨n1, { e with ram := ⟨e.ram.1, ?_⟩ }⟩
  rcases e.ram.2 with t | ⟨s1, k, t, t'⟩
  · have st := (held_halt t).1
    refine .paused (fun a ha => st a (by revert ha; revert a; decide)) (h.same (fun a ha => ?_) (fun a ha => st a (pole_scene a ha).1) (by rw [st _ (by decide)]; exact h.side))
    by_cases t : a = 0x746
    · rw [t]; exact st _ (by decide)
    · exact st a (pole_cells a (held_in_pole a ha t)).1
  · obtain ⟨x, y, y', z, d, st, s4, feet, s5⟩ := held_through t
    have b := (st.goes l (h.down d)).same s4
    have f := feet l b
    obtain ⟨w, m⟩ := f.scene b s5
    obtain ⟨held, we, me⟩ := clear_keeps w m t'
    have lock := tail_lock t'
    have all : ∀ a ∈ poleAll, c'.p.ram a = z a := fun a ha => by
      obtain ⟨_, c2, _, c4⟩ := pole_cells a ha
      refine Eq.trans ?_ (s5.1 a c2)
      rcases c4 with c | c | rfl
      · exact held a (.inl c)
      · exact held a (.inr c)
      · exact lock
    have clock {a : UInt16} (ha : a ∈ ([0x747, 0x77F, 0x759] : List UInt16)) : c'.p.ram a = x a := by
      have c : ∀ a ∈ ([0x747, 0x77F, 0x759] : List UInt16), a ∈ poleAll ∧ a < 0x800 ∧ inRanges heldRanges a = false ∧ inRanges poleFeetRanges a = false := by decide
      obtain ⟨c1, c2, c3, c4⟩ := c a ha
      exact (all a c1).trans ((f.same a c2 c4).trans ((s4.1 a (pole_cells a c1).2.1).trans (st.same a c2 c3)))
    have tick : MasterTick c.p.ram c'.p.ram := by
      have k7 := clock (a := 0x747) (by decide); have k9 := clock (a := 0x77F) (by decide)
      cases d.tick with
      | runs h1 h2 h3 => exact .runs h1 (k7.trans h2) (k9.trans h3)
      | stands h1 h2 h3 => exact .stands h1 (k7.trans h2) (k9.trans h3)
    exact .moved tick ((clock (by decide)).trans (d.same _ (by decide) (by decide) (by decide)))
      (f.held b e.ram.1.mem all ((held _ (.inr (by decide))).trans (clear_knows k)) we me)
end

/-! ## Any number of moves -/

/-- `Held` between two frames, with `$747` = 0. -/
structure HeldAt (l : Nat) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  untouched : Untouched c.p.ram
  up : c.p.ram 0x759 = 0
  free : c.p.ram 0x747 = 0
  state : Held l c.p.ram

theorem HeldAt.door {c : Plan.Core} (h : HeldAt l c) : Unit.Door c := ⟨h.entry, h.aligned, h.up, h.state.engine, h.free, h.untouched⟩
theorem HeldAt.walks {c : Plan.Core} (h : HeldAt l c) : Unit.Walks c := ⟨h.entry, h.aligned, h.up, h.state.engine, h.untouched⟩

section
attribute [local irreducible] last poleMap way loaderCells highRows slidMap sizes counts locks heights slidStays clearSky farSky

theorem HeldAt.next {c : Plan.Core} (h : HeldAt l c) {N E q : Nat} (ph : Phased N E q c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ count c'.p.ram = count c.p.ram ∧ HeldAt l c' ∧ (Phased N E (q + 1) c'.p.ram ∨ Phased (N + 1) E (q + 1) c'.p.ram) := by
  have en := Area.ending_entry last_fits h.entry h.untouched.timer.toTimed
  have coins : Known slotCells c.p.ram := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact slotBound_mem.2 ((clock_mem (passing_mem.1 en.ram.mem)).slots a ha)
  have x := held_frame h.entry coins h.state
  have v := Unit.Area.walks last_fits h.entry h.untouched h.free h.state.engine ph.small
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  obtain ⟨_, ⟨st, _⟩ | o⟩ := v.2 n c' t
  rotate_left
  · exact (o.ram.task_ne e.ram.1.mem.base.2.1).elim
  have e' : Entry last.Between c' := { e with ram := e.ram.1 }
  have al : Aligned c' := e'.aligned x.1 t (by simpa [VS.mem] using VS.sub_sound last_flags (e.ram.1.mem.glob 0x1FD))
  refine ⟨n1, Unit.count_of st.digits, ?_⟩
  cases e.ram.2 with
  | paused k st' =>
    obtain ⟨m, h1, h2, h3⟩ := ph
    exact ⟨⟨e', al, st.untouched st'.task, (k _ (by decide)).trans h.up, (k _ (by decide)).trans h.free, st'⟩, .inl ⟨m, h1, by omega, (k _ (by decide)).trans h3⟩⟩
  | moved tick up st' =>
    obtain ⟨z7, p7⟩ := tick.of_zero h.free
    exact ⟨⟨e', al, st.untouched st'.task, up.trans h.up, z7, st'⟩,
      .inr ((ph.moved (r' := c'.p.ram) (by rw [p7, phaseTick_eq ph.small]) 0).mono (by omega) (by omega))⟩

/-- **Any number `T` of moves of `$77F` later he is still held**, with the same screen's left edge, `$0E` = 5 and `$746` = 0. -/
theorem held_leg (l T N E k : Nat) (hT : 1 ≤ T) :
    Leg oneOne 1910 (fun q c => HeldAt l c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram)
      fun q c => HeldAt l c ∧ k ≤ count c.p.ram ∧ Phased (N + T) E q c.p.ram := by
  cases T with
  | zero => exact absurd hT (by decide)
  | succ T =>
    refine Leg.of_inv (fun q c => ∃ i, i ≤ T ∧ HeldAt l c ∧ k ≤ count c.p.ram ∧ Phased (N + i) E q c.p.ram)
      (fun q c h => ⟨0, Nat.zero_le _, h⟩) (fun q c _ ⟨i, _, h, _, ph⟩ => (h.next ph).1) ?_
    rintro q c n c' _ ⟨i, l, h, hk, ph⟩ t _
    obtain ⟨rfl, ct, h', ph' | ph'⟩ := (h.next ph).2 n c' t
    · exact .inl ⟨i, l, h', by rw [ct]; exact hk, ph'⟩
    · by_cases g : i = T
      · exact .inr ⟨h', by rw [ct]; exact hk, by rw [g] at ph'; exact ph'⟩
      · exact .inl ⟨i + 1, by omega, h', by rw [ct]; exact hk, ph'⟩
end

/-! ## Which screens these are -/

theorem held_c (a : Smb.Bound.SpeedLink.HC) (e : a.R = a.L + 255) (lo : 0xB6B ≤ a.L) (hi : a.L ≤ 0xB7B) :
    a.lp = 0x0B ∧ a.rp = 0x0C ∧ 0x6B ≤ a.lx ∧ a.lx ≤ 0x7B ∧ a.rx = a.lx - 1 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [Smb.Bound.SpeedLink.HC.L, Smb.Bound.SpeedLink.HC.R, Smb.Bound.SpeedLink.pos16] at *
  bv_decide

/-- The screen's left edge from `$B6B` to `$B7B`, by its position. -/
theorem held_edges (e : (Smb.Bound.SpeedLink.hc r).R = (Smb.Bound.SpeedLink.hc r).L + 255) (lo : 0xB6B ≤ (Smb.Bound.SpeedLink.hc r).L) (hi : (Smb.Bound.SpeedLink.hc r).L ≤ 0xB7B) :
    ∃ l ∈ heldEdges, Known (heldEdge l) r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := held_c _ e lo hi
  have all : ∀ u ∈ allBytes, 0x6B ≤ u → u ≤ 0x7B → u.toNat ∈ heldEdges ∧ u.toNat.toUInt8 = u ∧ (u.toNat - 1).toUInt8 = u - 1 := by native_decide
  obtain ⟨a, b, c⟩ := all _ (Play.mem_allBytes (r 0x71C)) h3 h4
  refine ⟨_, a, fun d hd => ?_⟩
  simp only [heldEdge, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact one_mem h1
  · exact one_mem h2
  · exact one_mem b.symm
  · exact one_mem (Eq.trans h5 c.symm)

#print axioms held_edges
#print axioms held_frame
#print axioms held_leg
end Smb.Level.Surface.Home
