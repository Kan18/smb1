import Smb.Level.Surface.StrollStairsJoint

/-!
# From the pole into the stairs: the pole, and all of it as one joint

`back_run`: he hangs on; or he goes over to `$C67`; or he is in the stairs at the screen's left edge, where the count begins (`Inside l 0`). `backJoint`: `$B0E9` to `$B15D`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Map (Known)
open Smb.Exec.Launch
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (X readX)

variable {r e x y z q : Ram} {l n : Nat}

/-- **What a movement on the pole does.** -/
inductive HangStep (l : Nat) (x z : Ram) : Prop
  | stays : x 0x789 ≠ 0 → z 0x789 = x 0x789 → z 0x86 = x 0x86 → Hangs l z → HangStep l x z
  | over : x 0x789 = 0 → x 0x86 = 0x59 → l ≠ 0x67 → z 0x86 = 0x67 → z 0x789 = 0x18 → Hangs l z → HangStep l x z
  | gone : x 0x789 = 0 → (x 0x86 = 0x67 ∨ l = 0x67) → Inside l 0 z → HangStep l x z

theorem back_spots : ∀ s ∈ backSpots, s.1 ∈ backEdges ∧ s.2 ∈ spots ∧ (s.2 = (0x59, 1) ∨ s.1 ≠ 0x67 ∧ s.2 = (0x67, 2)) := by native_decide
theorem back_over : ∀ l ∈ backEdges, l ≠ 0x67 → (l, ((0x67, 2) : UInt8 × UInt8)) ∈ backSpots ∧ l ∈ backEdges.filter (· != 0x67) := by native_decide
theorem back_low : ∀ l ∈ backEdges, ∀ u : UInt8, u = l.toUInt8 ∨ u = (l + 1).toUInt8 → l ≤ u.toNat ∧ u.toNat ≤ l + 1 := by
  intro l hl u hu
  have : ∀ l ∈ backEdges, l.toUInt8.toNat = l ∧ (l + 1).toUInt8.toNat = l + 1 := by native_decide
  obtain ⟨a, b⟩ := this l hl
  rcases hu with rfl | rfl <;> omega

/-- What the pole leaves alone. -/
theorem back_out : ∀ a ∈ ([0x45, 0x700, 0x703, 0x400, 0x783, 0x70A, 0x789, 0x86] : List UInt16), a < 0x800 ∧ (a ≠ 0x789 → a ≠ 0x86 → inRanges backRanges a = false) := by decide
theorem stays_back_wide {a : UInt16} (h : inRanges backRanges a = false) : inRanges backStaysRanges a = false := by
  have h : ∀ d ∈ backRanges, (d.1 ≤ a && a ≤ d.2) = false := by simpa [inRanges] using h
  have : ∀ d ∈ backStaysRanges, (d.1 ≤ a && a ≤ d.2) = false := fun d hd => h d (List.mem_filter.1 hd).1
  simpa [inRanges] using this

section
attribute [local irreducible] last clearSky clearMap way loaderCells stairsMap stairsAt skyAt

theorem Hangs.body (s : Backstage l r) (h : Hangs l r) (area : r 0x74E = 1) : Known clingHis r := fun d hd => by
  simp only [clingHis, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem h.state
  · exact one_mem h.rest.1
  · exact one_mem h.rest.2
  · exact one_mem h.page
  · exact one_mem s.one
  · rcases h.free with f | f <;> (dsimp only; rw [f]; decide)
  · exact one_mem s.size
  · simpa [VS.mem] using s.lock
  · exact one_mem area

theorem back_pre {p : UInt8 × UInt8} {ts : List UInt8} (s : Backstage l r) (h : Hangs l r) (m : last.Mem r) (auto : Known (autoCells 5 1) r) (a : At5 r p) (ht : r 0x789 ∈ ts) :
    ∀ d ∈ backPre l p ts, d.2.mem (r d.1) = true := by
  have b := cling_body (h.body s (last_size m).2.2) m
  unfold backPre
  refine fit_setAll fun d hd => ?_
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with ((((hd | rfl | rfl | rfl | rfl) | hd) | hd) | hd) | hd
  · exact b d hd
  · exact one_mem a.2
  · exact one_mem a.1
  · exact up_fit (a := 0xA0) (b := 0xA4) h.height.1 h.height.2
  · simpa [VS.mem] using ht
  · exact s.screen.2 d hd
  · exact s.around.map d hd
  · exact s.stairs d hd
  · exact auto d hd

/-- He hangs again. -/
theorem still_hangs {p : UInt8 × UInt8} (q : Known (backStill p) z) (hp : (l, p) ∈ backSpots) (side : z 0x789 ≤ 0x18) (run : z 0x783 ≤ z 0x789) (dir : z 0x45 ∈ dirs) : Hangs l z where
  state := one_of q (by simp [backStill, stillOn])
  rest := ⟨one_of q (by simp [backStill, stillOn]), one_of q (by simp [backStill, stillOn])⟩
  free := .inr (one_of q (by simp [backStill, stillOn]))
  page := one_of q (by simp [backStill, stillOn])
  place := ⟨p, hp, one_of q (by simp [backStill, stillOn]), one_of q (by simp [backStill, stillOn])⟩
  height := by rw [one_of q (a := 0xCE) (v := 0xA0) (by simp [backStill])]; decide
  side := side
  run := run
  dir := dir

/-- He comes in. -/
theorem comes_in (q : Known (backIn l) z) (hl : l ∈ backEdges) (m : last.Mem z) (run : z 0x783 = 0) (dir : z 0x45 ∈ dirs) : Inside l 0 z := by
  have g {a : UInt16} {v : UInt8} (h : (a, VS.set [v]) ∈ backIn l) : z a = v := one_of q h
  have z9 : z 0x9F = 0 := g (by simp [backIn])
  have z4 : z 0x433 = 0 := g (by simp [backIn])
  have px : z 0x86 = l.toUInt8 ∨ z 0x86 = (l + 1).toUInt8 := by simpa [VS.mem] using q (0x86, .set [l.toUInt8, (l + 1).toUInt8]) (by simp [backIn])
  obtain ⟨lo, hi⟩ := back_low l hl _ px
  have x : readX z = ⟨0, 0, 2, z 0x45, z 0x700, z 0x703⟩ := by
    unfold readX; rw [g (a := 0x57) (v := 0) (by simp [backIn]), g (a := 0x705) (v := 0) (by simp [backIn]), g (a := 0x33) (v := 2) (by simp [backIn])]
  refine ⟨Nat.zero_le _, g (by simp [backIn]), by rw [g (a := 0x57) (v := 0) (by simp [backIn])]; decide, odd_of (q (0x490, odds) (by simp [backIn])), g (by simp [backIn]), run, ?_, lo, ?_,
    .inl ⟨g (by simp [backIn]), g (by simp [backIn]), z9⟩⟩
  · rw [z9, z4]; exact (pulls_rest _ (glob0 m).2.2.2).1
  · obtain ⟨w, hw⟩ := (from_parts stair_count).1 _ (show cut (ofX (readX z)) ∈ footStarts by rw [x]; exact rest_starts dir _ _)
    refine ⟨w, hw, ?_⟩
    have f := (z 0x400).toNat_lt
    show 256 * (z 0x86).toNat + (z 0x400).toNat ≤ inFrom l + w
    unfold inFrom; omega
end

section
attribute [local irreducible] last clearSky clearMap way loaderCells stairsMap stairsAt skyAt backPre backHints

theorem back_run {c : Plan.Core} (at_ : At 0xB0E9 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram) (auto : Known (autoCells 5 1) c.p.ram) (s : Backstage l c.p.ram)
    (h : Hangs l c.p.ram) : Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 backRanges c.p.ram c' ∧ HangStep l c.p.ram c'.p.ram ∧ c'.p.ram 0x0E = 5 ∧ c'.p.ram 0xB5 = 1 := by
  obtain ⟨p, hs, a5⟩ := h.place
  obtain ⟨hl, _, two⟩ := back_spots _ hs
  have dir {z : Ram} (k : z 0x45 = c.p.ram 0x45) : z 0x45 ∈ dirs := by rw [k]; exact h.dir
  by_cases t0 : c.p.ram 0x789 = 0
  rotate_left
  · refine (Area.cases stays_back (q := (backPre l p waits24, backStill p)) (List.mem_map.2 ⟨(l, p), hs, rfl⟩) at_ fl (back_pre s h m auto a5 (waits_mem h.side t0)) m).mono fun c' ⟨a, q⟩ => ?_
    have q : Known (backStill p) c'.p.ram := q
    have k {i : UInt16} (li : i < 0x800) (ni : inRanges backStaysRanges i = false) := a.same i li ni
    have k9 : c'.p.ram 0x789 = c.p.ram 0x789 := k (by decide) (by decide)
    refine ⟨⟨a.here, a.flags, a.mem, fun i li ni => a.same i li (stays_back_wide ni)⟩, .stays t0 k9 ((one_of q (by simp [backStill, stillOn])).trans a5.1.symm)
      (still_hangs q hs (by rw [k9]; exact h.side) (by rw [k9, k (by decide) (by decide)]; exact h.run) (dir (k (by decide) (by decide)))), one_of q (by simp [backStill, stillOn]), one_of q (by simp [backStill, stillOn])⟩
  have run0 : c.p.ram 0x783 = 0 := by have := h.run; rw [t0] at this; exact UInt8.le_antisymm this UInt8.zero_le
  have at0 : c.p.ram 0x789 ∈ ([0] : List UInt8) := List.mem_singleton.2 t0
  rcases two with rfl | ⟨far, rfl⟩
  · refine (Area.cases goes_back (List.mem_map.2 ⟨l, hl, rfl⟩) at_ fl (back_pre s h m auto a5 at0) m).mono fun c' ⟨a, q⟩ => ⟨a, ?_⟩
    have k {i : UInt16} (li : i < 0x800) (ni : inRanges backRanges i = false) := a.same i li ni
    have q : Known (if l = 0x67 then backIn l else (0x789, .set [0x18]) :: backStill (0x67, 2)) c'.p.ram := q
    by_cases e : l = 0x67
    · rw [ite_eq_left e] at q
      exact ⟨.gone t0 (.inr e) (comes_in q hl a.mem ((k (by decide) (by decide)).trans run0) (dir (k (by decide) (by decide)))), one_of q (by simp [backIn]), one_of q (by simp [backIn])⟩
    · rw [ite_eq_right e] at q
      have k9 : c'.p.ram 0x789 = 0x18 := one_of q List.mem_cons_self
      have q' : Known (backStill (0x67, 2)) c'.p.ram := fun d hd => q d (List.mem_cons_of_mem _ hd)
      exact ⟨.over t0 a5.1 e (one_of q' (by simp [backStill, stillOn])) k9
        (still_hangs q' (back_over l hl e).1 (by rw [k9]; decide) (by rw [k9, k (by decide) (by decide), run0]; decide) (dir (k (by decide) (by decide)))), one_of q' (by simp [backStill, stillOn]), one_of q' (by simp [backStill, stillOn])⟩
  · refine (Area.cases gone_back (List.mem_map.2 ⟨l, (back_over l hl far).2, rfl⟩) at_ fl (back_pre s h m auto a5 at0) m).mono fun c' ⟨a, q⟩ => ⟨a, ?_⟩
    have k {i : UInt16} (li : i < 0x800) (ni : inRanges backRanges i = false) := a.same i li ni
    have q : Known (backIn l) c'.p.ram := q
    exact ⟨.gone t0 (.inl a5.1) (comes_in q hl a.mem ((k (by decide) (by decide)).trans run0) (dir (k (by decide) (by decide)))), one_of q (by simp [backIn]), one_of q (by simp [backIn])⟩
end

/-! ## As a joint -/

/-- On the pole, or in the stairs with time left. -/
def Somewhere (l : Nat) (r : Ram) : Prop := Backstage l r ∧ (Hangs l r ∨ ∃ n, n < inTime l ∧ Inside l n r)

/-- **What his routine and the collision do.** -/
structure BackStep (x z : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges backAll a = false → z a = x a
  stage : ∀ l, Somewhere l x → Backstage l z
  hang : ∀ l, Backstage l x → Hangs l x → HangStep l x z
  walk : ∀ l n, Backstage l x → n < inTime l → Inside l n x → Inside l (n + 1) z

theorem back_one {l' : Nat} (h : l ∈ backEdges ∧ Known (heldEdge l) r) (h' : l' ∈ backEdges ∧ Known (heldEdge l') r) : l' = l := by
  have e := (edge_at h'.2).2.2.1.symm.trans (edge_at h.2).2.2.1
  have : ∀ a ∈ backEdges, ∀ b ∈ backEdges, a.toUInt8 = b.toUInt8 → a = b := by native_decide
  exact this _ h'.1 _ h.1 e

theorem back_apart {a : UInt16} (h : inRanges backAll a = false) : inRanges backRanges a = false ∧ inRanges autoRanges a = false ∧ inRanges shoveRanges a = false := by
  simpa [backAll, inRanges, List.any_append, and_assoc] using h

/-- The stairs and the scene are written by neither. -/
theorem stage_out : ∀ a, a ∈ sceneCells ∨ a ∈ skyAt ∨ a ∈ stairsAt ∨ a ∈ ([0x70B, 0x723, 0x71A, 0x71B, 0x71C, 0x71D, 0x746] : List UInt16) →
    a < 0x800 ∧ inRanges backRanges a = false ∧ inRanges shoveRanges a = false ∧ a ≠ 0x1ED ∧ a ≠ 0x1EE := by
  have h : ((sceneCells ++ (skyAt ++ (stairsAt ++ [0x70B, 0x723, 0x71A, 0x71B, 0x71C, 0x71D, 0x746]))).all fun a =>
      decide (a < 0x800) && !inRanges backRanges a && !inRanges shoveRanges a && a != 0x1ED && a != 0x1EE) = true := by native_decide
  intro a ha
  simpa [and_assoc] using List.all_eq_true.1 h a (by simpa [or_assoc] using ha)
theorem auto_out : ∀ a, a ∈ skyAt ∨ a ∈ stairsAt ∨ a ∈ ([0x70B, 0x723, 0x746] : List UInt16) → a < 0x800 ∧ inRanges moveRanges a = false ∧ inRanges autoRanges a = false := by
  have h : ((skyAt ++ (stairsAt ++ [0x70B, 0x723, 0x746])).all fun a => decide (a < 0x800) && !inRanges moveRanges a && !inRanges autoRanges a) = true := by native_decide
  intro a ha
  simpa [and_assoc] using List.all_eq_true.1 h a (by simpa [or_assoc] using ha)

section
attribute [local irreducible] last clearSky clearMap way loaderCells stairsMap stairsAt skyAt

/-- The end of either way, from what the scene and his height are there. -/
theorem Backstage.after (s : Backstage l x) (en : z 0x0E = 5) (one : z 0xB5 = 1)
    (k : ∀ a, a ∈ sceneCells ∨ a ∈ skyAt ∨ a ∈ stairsAt ∨ a ∈ ([0x70B, 0x723, 0x71A, 0x71B, 0x71C, 0x71D, 0x746] : List UInt16) → z a = x a) : Backstage l z := by
  have o {a : UInt16} (ha : a ∈ ([0x70B, 0x723, 0x71A, 0x71B, 0x71C, 0x71D, 0x746] : List UInt16)) : z a = x a := k a (.inr (.inr (.inr ha)))
  exact ⟨en, (o (by decide)).trans s.task, one, (o (by decide)).trans s.size, by rw [o (by decide)]; exact s.lock,
    ⟨s.screen.1, edge_same s.screen.2 fun a ha => o (by revert ha; revert a; decide)⟩, s.around.same fun a ha => k a (ha.elim .inl fun h => .inr (.inl h)),
    stairs_same s.stairs fun a ha => k a (.inr (.inr (.inl ha))),
    s.load.same (fun a ha => k a (.inl (loader_in ha))) (k _ (.inl due_in)) (by omega)⟩

theorem HangStep.height (h : HangStep l x z) : z 0x1D ∈ ([0, 2, 3] : List UInt8) ∧ z 0xCE ∈ ups 0xA0 0xAA ∧ z 0x490 &&& 1 = 1 := by
  have hang (g : Hangs l z) : z 0x1D ∈ ([0, 2, 3] : List UInt8) ∧ z 0xCE ∈ ups 0xA0 0xAA ∧ z 0x490 &&& 1 = 1 :=
    ⟨by rw [g.state]; decide, ups_mem (UInt8.le_iff_toNat_le.1 g.height.1) (Nat.le_trans (UInt8.le_iff_toNat_le.1 g.height.2) (by decide)), by rcases g.free with a | a <;> rw [a] <;> decide⟩
  cases h with
  | stays _ _ _ g => exact hang g
  | over _ _ _ _ _ g => exact hang g
  | gone _ _ g =>
    refine ⟨?_, ?_, g.free⟩ <;> rcases g.phase with ⟨a, b, _⟩ | ⟨j, a, _⟩
    · rw [a]; decide
    · omega
    · rw [b]; exact ups_mem (by decide) (by decide)
    · omega

theorem Inside.height (h : Inside l n z) : z 0x1D ∈ ([0, 2, 3] : List UInt8) ∧ z 0xCE ∈ ups 0xA0 0xAA := by
  have t := h.time
  rcases h.phase with ⟨a, b, _⟩ | ⟨j, a, b, _, c, d, _⟩
  · exact ⟨by rw [a]; decide, by rw [b]; exact ups_mem (by decide) (by decide)⟩
  · have := tri_small j (by unfold inTime at t; split at t <;> omega)
    exact ⟨by rw [b]; decide, ups_mem c (by omega)⟩
end

section
attribute [local irreducible] last clearSky clearMap way loaderCells stairsMap stairsAt skyAt ups

theorem walk_run {c : Plan.Core} {x0 : Box} (hpc : x0.pc = 0xB0E9) (h5 : (autoCut last.G).pre x0 = true) (h1 : x0.s = 0xF5) (f : last.Fit x0 c) (auto : Known (autoCells 5 1) c.p.ram)
    (s : Backstage l c.p.ram) (hn : n < inTime l) (g : Inside l n c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 backAll c.p.ram c' ∧ BackStep c.p.ram c'.p.ram ∧ Backstage l c'.p.ram ∧ Inside l (n + 1) c'.p.ram := by
  refine ((autoJoint last last_auto).sound hpc h5 f trivial).bind fun c1 ⟨⟨b, hb, fit⟩, w, sv⟩ => ?_
  have hb : b = _ := List.mem_singleton.1 hb
  subst hb
  have fh := fit.hold
  have w : Autoed c.p.ram c1.p.ram := w
  have at1 : At 0xB15A 0xF5 c1 := ⟨fh.pc, fit.code, fh.bad, fh.i, fit.ctrl, fh.sp.trans h1⟩
  have fl1 := mem_flags _ fh.p
  have auto1 : Known (autoCells 5 1) c1.p.ram := fun d hd => by
    have : ∀ d ∈ autoCells 5 1, d.1 < 0x800 ∧ inRanges autoRanges d.1 = false := by decide
    rw [w.same _ (this d hd).1 (this d hd).2]; exact auto d hd
  obtain ⟨q, qx, stp⟩ := w.stepped
  have kq {a : UInt16} (n1 : a ≠ 0x1ED) (n2 : a ≠ 0x1EE) : q a = c.p.ram a := qx a n1 n2
  have sq : Backstage l q := s.after ((kq (by decide) (by decide)).trans s.engine) ((kq (by decide) (by decide)).trans s.one) fun a ha => kq (stage_out a ha).2.2.2.1 (stage_out a ha).2.2.2.2
  -- whichever `l` and `n` it is
  have go (n' : Nat) (hn' : n' < inTime l) (g' : Inside l n' c.p.ram) : Strides5 l n' q c1.p.ram ∧ (∀ a ∈ sceneCells, c1.p.ram a = q a) ∧ ∀ a ∈ ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16), c1.p.ram a = q a := by
    have gq : Inside l n' q := g'.same (fun a ha => kq (by revert ha; revert a; decide) (by revert ha; revert a; decide)) ((kq (by decide) (by decide)).trans g'.run)
    exact gq.moves sq hn' ((kq (by decide) (by decide)).trans (last_size f.mem).2.2) ((kq (by decide) (by decide)).trans w.right) stp
  obtain ⟨m5, sc, se⟩ := go n hn g
  have st1 : Known stairsMap c1.p.ram := stairs_same s.stairs fun a ha => w.same a (auto_out a (.inr (.inl ha))).1 (auto_out a (.inr (.inl ha))).2.2
  refine (stair_run at1 fl1 fit.mem auto1 s.screen.1 hn m5 st1).mono fun c2 ⟨a, ft⟩ => ?_
  have same : ∀ i, i < 0x800 → inRanges backAll i = false → c2.p.ram i = c.p.ram i := fun i li ni =>
    (a.same i li (back_apart ni).2.2).trans (w.same i li (back_apart ni).2.1)
  have edge : ∀ i ∈ ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16), c1.p.ram i = c.p.ram i := fun i hi =>
    (se i hi).trans (kq (by revert hi; revert i; decide) (by revert hi; revert i; decide))
  have stage : Backstage l c2.p.ram := s.after ft.engine ft.one fun i hi => by
    refine (a.same i (stage_out i hi).1 (stage_out i hi).2.2.1).trans ?_
    rcases hi with hi | hi | hi | hi
    · exact (sc i hi).trans (kq (stage_out i (.inl hi)).2.2.2.1 (stage_out i (.inl hi)).2.2.2.2)
    · exact w.same i (auto_out i (.inl hi)).1 (auto_out i (.inl hi)).2.2
    · exact w.same i (auto_out i (.inr (.inl hi))).1 (auto_out i (.inr (.inl hi))).2.2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact w.same _ (by decide) (by decide)
      · exact w.same _ (by decide) (by decide)
      · exact edge _ (by decide)
      · exact edge _ (by decide)
      · exact edge _ (by decide)
      · exact edge _ (by decide)
      · exact w.same _ (by decide) (by decide)
  have next (n' : Nat) (hn' : n' < inTime l) (g' : Inside l n' c.p.ram) : Inside l (n' + 1) c2.p.ram := (go n' hn' g').1.inside s.screen.1 hn' ft
  refine ⟨⟨a.here, a.flags, a.mem, same⟩, ⟨same, fun l' h' => ?_, fun l' s' h' => ?_, fun l' n' s' hn' g' => ?_⟩, stage, next n hn g⟩
  · rw [back_one s.screen h'.1.screen]; exact stage
  · exfalso; have e := h'.state
    rcases g.phase with ⟨b, _⟩ | ⟨_, _, b, _⟩ <;> (rw [b] at e; exact absurd e (by decide))
  · obtain rfl := back_one s.screen s'.screen
    exact next n' hn' g'

/-- **His routine and the collision**, `$B0E9` to `$B15D`. -/
def backJoint : Joint last where
  cut := backCut
  eff := BackStep
  need r := ∃ l, Somewhere l r
  sound := by
    rintro x c hpc hpre f ⟨l, s, way⟩
    have hh := f.hold
    simp only [backCut, clingCut, Bool.and_eq_true] at hpre
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hpre
    have h1 : x.s = 0xF5 := by simpa using h1
    have at_ : At 0xB0E9 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : Known (autoCells 5 1) c.p.ram := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    have fin (c' : Plan.Core) (a : last.Across 0xB15D 0xF5 backAll c.p.ram c') (s' : Backstage l c'.p.ram)
        (w : c'.p.ram 0x1D ∈ ([0, 2, 3] : List UInt8) ∧ c'.p.ram 0xCE ∈ ups 0xA0 0xAA ∧ c'.p.ram 0x490 &&& 1 = 1) (b : BackStep c.p.ram c'.p.ram) :
        (∃ y ∈ backCut.after x, last.Fit y c') ∧ BackStep c.p.ram c'.p.ram ∧ ∀ i ∈ saved, c'.p.ram i = c.p.ram i := by
      refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a fun d hd => ?_⟩, b, fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
      simp only [backNew, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact one_mem s'.engine
      · simpa [VS.mem] using w.1
      · simpa [VS.mem] using w.2.1
      · exact one_mem s'.one
      · exact odds_mem w.2.2
    rcases way with g | ⟨n, hn, g⟩
    · refine (back_run at_ fl f.mem auto s g).mono fun c' ⟨a, b, e5, one⟩ => ?_
      have a' : last.Across 0xB15D 0xF5 backAll c.p.ram c' := ⟨a.here, a.flags, a.mem, fun i li ni => a.same i li (back_apart ni).1⟩
      have s' : Backstage l c'.p.ram := s.after e5 one fun i hi => a.same i (stage_out i hi).1 (stage_out i hi).2.1
      refine fin c' a' s' b.height ⟨a'.same, fun l' h' => ?_, fun l' s2 h2 => ?_, fun l' n' s2 _ g' => ?_⟩
      · rw [back_one s.screen h'.1.screen]; exact s'
      · obtain rfl := back_one s.screen s2.screen
        exact b
      · exfalso; have e := g.state
        rcases g'.phase with ⟨b, _⟩ | ⟨_, _, b, _⟩ <;> (rw [b] at e; exact absurd e (by decide))
    · refine (walk_run hpc h5 h1 f auto s hn g).mono fun c' ⟨a, b, s', g'⟩ => ?_
      exact fin c' a s' ⟨g'.height.1, g'.height.2, g'.free⟩ b
end

#print axioms backJoint
end Smb.Level.Surface.Home
