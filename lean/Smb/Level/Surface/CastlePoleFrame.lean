import Smb.Level.Surface.CastleStrideFrame

/-!
# A frame on the pole, with the count of the loader and `$77F`

`pole_frame`: as `way_run`, with the world of the walk (`World`), and with `$77F`: the frame is paused, or it moves it. `drops`: behind the frame in which he comes off
the pole he is at the start of the walk (`Walking`), on the block, his next three movements on it (`Early 3`).
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Map (Known)

variable {r e : Ram}

/-! ## His routine, with his speed down -/

/-- From where a frame can take him off the pole. -/
theorem HoldStep.left (h : HoldStep r e) (p6 : e 0x86 = 0x6B) : r 0x789 = 0 ∧ r 0x86 = 0x67 := by
  obtain ⟨z, _, p, hp, ⟨h1, _, _⟩, mv⟩ := h.move
  have o := grips_onward p hp
  have at_ {st x f y : UInt8} (post : ∀ d ∈ gripPost z st x f [y], d.2.mem (e d.1) = true) : e 0x86 = x := by simpa [VS.mem] using post (0x86, .set [x]) (by simp [gripPost])
  have two : p.1 = 0x59 ∨ p.1 = 0x67 := by
    by_cases c : p.1 = 0x59
    · exact .inl c
    · exact .inr (o.2.2.1 c).1
  rcases mv with ⟨_, _, post⟩ | ⟨z0, post⟩
  · have := at_ post
    rw [p6] at this
    rcases two with e | e <;> rw [e] at this <;> exact absurd this (by decide)
  · have post : ∀ d ∈ nextPostTail z p, d.2.mem (e d.1) = true := fun d hd => post d (List.mem_cons_of_mem _ hd)
    unfold nextPostTail at post
    split at post
    · have := at_ post
      rw [p6] at this; exact absurd this (by decide)
    · rename_i c
      exact ⟨z0, h1.trans (o.2.2.1 c).1⟩
theorem HoldStep.near (h : HoldStep r e) : e 0x86 ≤ 0x6B := by
  obtain ⟨z, _, p, hp, _, mv⟩ := h.move
  have o := grips_onward p hp
  have at_ {st x f y : UInt8} (post : ∀ d ∈ gripPost z st x f [y], d.2.mem (e d.1) = true) : e 0x86 = x := by simpa [VS.mem] using post (0x86, .set [x]) (by simp [gripPost])
  rcases mv with ⟨_, _, post⟩ | ⟨z0, post⟩
  · rw [at_ post]; exact o.2.2.2.2
  · have post : ∀ d ∈ nextPostTail z p, d.2.mem (e d.1) = true := fun d hd => post d (List.mem_cons_of_mem _ hd)
    unfold nextPostTail at post
    split at post
    · rw [at_ post]; decide
    · rw [at_ post]; decide

structure DropStep (r r' : Ram) : Prop where
  hold : HoldStep r r'
  flat : 0xA0 ≤ r 0xCE → r' 0x86 = 0x6B → r' 0x9F = 0

theorem last_grab : ∀ p ∈ grips, p.1 = 0x67 → 0xA0 ≤ p.2.2 → p = lastGrab := by decide

section
attribute [local irreducible] last hangCase nextCase holdHints poleMap screens overCases grips sizes

def dropJoint : Joint last where
  cut := holdCut
  eff := DropStep
  need := Grip
  sound := by
    intro x c hpc hpre f n
    have hh := f.hold
    have hpre0 := hpre
    simp only [holdCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xB0E9 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : ∀ d ∈ autoCells 5 1, d.2.mem (c.p.ram d.1) = true := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    by_cases dr : c.p.ram 0x789 = 0 ∧ c.p.ram 0x86 = 0x67 ∧ 0xA0 ≤ c.p.ram 0xCE
    rotate_left
    · refine (holdJoint.sound hpc hpre0 f n).mono ?_
      rintro c' ⟨a, b, k⟩
      have b : HoldStep c.p.ram c'.p.ram := b
      exact ⟨a, ⟨b, fun y p6 => absurd ⟨(b.left p6).1, (b.left p6).2, y⟩ dr⟩, k⟩
    obtain ⟨t0, x67, y⟩ := dr
    obtain ⟨t, sc, hs, z, hz, p, hp, g⟩ := n
    have one {a : UInt16} {v : UInt8} (h : (a, VS.set [v]) ∈ gripCells sc z p.1 p.2.1 [p.2.2]) : c.p.ram a = v := by simpa [VS.mem] using g _ h
    have here : c.p.ram 0x86 = p.1 ∧ c.p.ram 0x33 = p.2.1 ∧ c.p.ram 0xCE = p.2.2 := ⟨one (by simp [gripCells]), one (by simp [gripCells]), one (by simp [gripCells])⟩
    have ep : p = lastGrab := last_grab p hp (here.1.symm.trans x67) (by rw [← here.2.2]; exact y)
    subst ep
    have eng : c.p.ram 0x0E = 5 := by simpa [VS.mem] using auto (0x0E, .set [5]) (by simp [autoCells])
    have hq : dropCase sc z ∈ dropCases := List.mem_flatMap.2 ⟨sc, hs, List.mem_map.2 ⟨z, hz, rfl⟩⟩
    refine (Area.cases drop_table hq at_ fl (next_pre g auto t0) f.mem).mono ?_
    rintro c' ⟨a, b⟩
    have b0 : c'.p.ram 0x9F = 0 := by simpa [VS.mem] using b (0x9F, .set [0]) List.mem_cons_self
    have b : ∀ d ∈ nextPost z lastGrab, d.2.mem (c'.p.ram d.1) = true := fun d hd => b d (List.mem_cons_of_mem _ hd)
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a fun d hd => ?_⟩, ⟨⟨a.same, z, hz, lastGrab, hp, here, .inr ⟨t0, b⟩⟩, fun _ _ => b0⟩,
      fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
    have g' : ∀ d ∈ gripPost z 0 0x6B 2 [0xA0], d.2.mem (c'.p.ram d.1) = true := fun d hd => b d (List.mem_cons_of_mem _ hd)
    simp only [holdNew, List.mem_cons, List.not_mem_nil, or_false] at hd
    have eng' : c'.p.ram 0x0E = 5 := (a.same 0x0E (by decide) (by decide)).trans eng
    have at' {i : UInt16} {v : UInt8} (h : (i, VS.set [v]) ∈ gripPost z 0 0x6B 2 [0xA0]) : c'.p.ram i = v := by simpa [VS.mem] using g' _ h
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_mem eng'
    · dsimp only; rw [at' (i := 0x1D) (v := 0) (by simp [gripPost])]; decide
    · exact one_mem (at' (by simp [gripPost]))
    · dsimp only; rw [at' (i := 0xCE) (v := 0xA0) (by simp [gripPost])]; decide
    · exact one_mem (at' (by simp [gripPost]))
end

section
attribute [local irreducible] last poleMap way loaderCells walkList startList falls beside

theorem pole_kinds : last.Kinds dropWatch stWay (0xAEF6, lastWay) dropHead (threeOf dropHead dropJoint) strideTail strideEnd where
  start := last_dropStart
  gate := ⟨_, last_dropGate⟩
  head := ⟨_, last_dropHead⟩
  tail := ⟨_, last_strideTail⟩
  within := drop_within
  ext := Area.routine last_loader
  low := last_low

/-! ## The frame -/

theorem drop_scene {a : UInt16} (h : a ∈ sceneCells) : a ∈ dropHead.held := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (in_scene h))
theorem drop_grip {a : UInt16} (h : a ∈ gripCellsAt) : a ∈ dropHead.held := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (gripped_in h))
theorem drop_phase : (0x77F : UInt16) ∈ dropHead.held := List.mem_cons_of_mem _ List.mem_cons_self
theorem drop_fall : (0x9F : UInt16) ∈ dropHead.held := List.mem_cons_self
theorem grip_clocks : ∀ i ∈ gripCellsAt, i ≠ 0x783 → i ≠ 0x789 → i < 0x800 ∧ inRanges clockRanges i = false := by decide
theorem grip_tail : ∀ i ∈ gripCellsAt, i ∈ tailAt := by decide

theorem World.near (h : World r) (k : ∀ a ∈ sceneCells, e a = r a) (p : r 0x86 ≤ 0x6B) (p' : e 0x86 ≤ 0x6B) : World e := by
  have p := UInt8.le_iff_toNat_le.1 p
  have p' := UInt8.le_iff_toNat_le.1 p'
  simp only [show (0x6B : UInt8).toNat = 0x6B from rfl] at p p'
  refine ⟨idle_keep h.idle k, way_same h.way fun a ha => k a (way_in ha), by omega, ?_⟩
  exact h.count.2.scrolled (u := 0) (fun a ha => k a (loader_in ha)) (by rw [k _ due_in]; rfl) (by omega) (by omega)

theorem World.map (h : World r) : MapAt r := fun d hd => Map.tells_mem (List.all_eq_true.1 pole_way d hd) h.way

theorem Grip.near (g : Grip r) : r 0x86 ≤ 0x6B := by
  obtain ⟨_, sc, _, z, _, p, hp, k⟩ := g
  have : r 0x86 = p.1 := by simpa [VS.mem] using k (0x86, .set [p.1]) (by simp [gripCells])
  rw [this]; exact (grips_onward p hp).2.2.2.2

theorem Grip.down {x : Ram} (g : Grip r) (w : World x) (d : Down dropHead r x) : Grip x :=
  g.move (fun i hi n1 n2 => d.same i (drop_grip hi) (grip_clocks i hi n1 n2).1 (grip_clocks i hi n1 n2).2) (by rw [d.t789 (drop_grip (by decide))]; exact lower_le g.1) w.map

theorem World.start {x : Ram} (h : World r) (g : Grip r) (d : Down dropHead r x) : World x :=
  h.near (fun a ha => d.same a (drop_scene ha) (scene_keep ha).1 (scene_keep ha).2.1) g.near (by rw [d.same _ (drop_grip (by decide)) (by decide) (by decide)]; exact g.near)

/-- A frame on the pole. -/
inductive Perched (r e : Ram) : Prop
  | paused : e 0x77F = r 0x77F → (∀ a ∈ gripCellsAt, e a = r a) → Perched r e
  | moved : e 0x77F = phaseTick (r 0x77F) → Gripped r e → (e 0x86 = 0x6B → e 0x9F = 0) → Perched r e

theorem Perched.gripped (h : Perched r e) : Gripped r e := by
  cases h with
  | paused _ k => exact .inl k
  | moved _ k _ => exact k

/-- **One frame on the pole**, his feet at the block. -/
theorem pole_frame {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (auto : Known autos c.p.ram)
    (wd : World c.p.ram) (g : Grip c.p.ram) (low : 0xA0 ≤ c.p.ram 0xCE) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ World r ∧ Known autos r ∧ r 0x759 = c.p.ram 0x759 ∧ Perched c.p.ram r) c' := by
  have start : ∀ d ∈ stWay, d.2.mem (c.p.ram d.1) = true := by
    intro d hd
    simp only [stWay, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | ((hd | hd) | hd) | hd
    · exact auto _ (by simp)
    · exact coins d hd
    · exact auto d (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact .inr hd)
    · exact wd.idle d hd
    · exact wd.way d hd
  have went {e : Ram} (t : Trip false true dropHead (effs2 (threeOf dropHead dropJoint)) c.p.ram e) :
      World e ∧ e 0x77F = phaseTick (c.p.ram 0x77F) ∧ Gripped c.p.ram e ∧ e 0x759 = c.p.ram 0x759 ∧ (e 0x86 = 0x6B → e 0x9F = 0) := by
    obtain ⟨x, y, d, eff, st⟩ := three_through t
    obtain ⟨w, fl⟩ : DropStep x y := eff
    have wx := wd.start g d
    have k : ∀ a ∈ gripCellsAt, e a = y a := fun a ha => st.1 a (drop_grip ha)
    have near : e 0x86 ≤ 0x6B := by rw [k _ (by decide)]; exact w.near
    have down (i : UInt16) (hi : i ∈ gripCellsAt) (n1 : i ≠ 0x783) (n2 : i ≠ 0x789) : x i = c.p.ram i :=
      d.same i (drop_grip hi) (grip_clocks i hi n1 n2).1 (grip_clocks i hi n1 n2).2
    refine ⟨wx.near (fun a ha => (st.1 a (drop_scene ha)).trans (w.same a (scene_keep ha).1 (scene_keep ha).2.2)) (g.down wx d).near near, ?_, ?_, ?_, fun p6 => ?_⟩
    · rw [st.1 _ drop_phase, w.same _ (by decide) (by decide)]; exact d.phase drop_phase
    · exact .inr ⟨x, y, down, d.t783 (drop_grip (by decide)), d.t789 (drop_grip (by decide)), w, k⟩
    · rw [k _ (by decide), w.same _ (by decide) (by decide)]; exact down _ (by decide) (by decide) (by decide)
    · rw [st.1 _ drop_fall]
      exact fl (by rw [down _ (by decide) (by decide) (by decide)]; exact low) ((k _ (by decide)).symm.trans p6)
  have x := pole_kinds.route he start (three_needs fun x d => g.down (wd.start g d) d) fun _ _ _ t => tail_needs (went t).1
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  have both : World c'.p.ram ∧ c'.p.ram 0x759 = c.p.ram 0x759 ∧ Perched c.p.ram c'.p.ram := by
    rcases e.ram.2 with t | ⟨s1, _, t, t'⟩
    · have st := three_halt t
      have k : ∀ a ∈ gripCellsAt, c'.p.ram a = c.p.ram a := fun a ha => st.1 a (drop_grip ha)
      exact ⟨wd.same (fun a ha => st.1 a (drop_scene ha)) (k _ (by decide)), k _ (by decide), .paused (st.1 _ drop_phase) k⟩
    · obtain ⟨w1, p1, g1, u1, f1⟩ := went t
      obtain ⟨k, w2⟩ := tail_keeps w1 t'
      have k' : ∀ a ∈ gripCellsAt, c'.p.ram a = s1 a := fun a ha => k a (grip_tail a ha)
      refine ⟨w2, (k' _ (by decide)).trans u1, .moved ((k _ (by decide)).trans p1) ?_ fun p6 => (k _ (by decide)).trans (f1 ((k' _ (by decide)).symm.trans p6))⟩
      rcases g1 with q | ⟨a, b, q1, q2, q3, q4, q5⟩
      · exact .inl fun i hi => (k' i hi).trans (q i hi)
      · exact .inr ⟨a, b, q1, q2, q3, q4, fun i hi => (k' i hi).trans (q5 i hi)⟩
  exact ⟨n1, { e with ram := ⟨e.ram.1, both.1, auto_keep auto both.2.2.gripped, both.2.1, both.2.2⟩ }⟩

/-! ## Off the pole -/

/-- What the walk needs of his cells, and what the pole leaves alone: his animation, his moving direction, and the screen's edges, both. -/
structure Swift (r : Ram) : Prop where
  anim : r 0x700 ≤ 0x40
  set : r 0x703 = 0 ∨ (0x1C ≤ r 0x703 ∧ r 0x703 ≤ 0x40)
  dir : r 0x45 = 1 ∨ r 0x45 = 2
  edge : ∃ n ∈ edges, Known (edgeCells n) r ∧ n ≤ 0xC49

theorem Gripped.still (k : Gripped r e) : ∀ i ∈ ([0x45, 0x700, 0x703, 0x71A, 0x71B, 0x71C, 0x71D] : List UInt16), e i = r i := by
  intro i hi
  have c : i ∈ gripCellsAt ∧ i ≠ 0x783 ∧ i ≠ 0x789 ∧ i < 0x800 ∧ inRanges holdRanges i = false := by revert hi; revert i; decide
  rcases k with k | ⟨a, b, k1, _, _, w, k4⟩
  · exact k i c.1
  · exact (k4 i c.1).trans ((w.same i c.2.2.2.1 c.2.2.2.2).trans (k1 i c.1 c.2.1 c.2.2.1))

theorem Swift.keep (h : Swift r) (k : Gripped r e) : Swift e := by
  have k := k.still
  refine ⟨by rw [k _ (by decide)]; exact h.anim, by rw [k _ (by decide)]; exact h.set, by rw [k _ (by decide)]; exact h.dir, ?_⟩
  obtain ⟨n, hn, x, far⟩ := h.edge
  refine ⟨n, hn, fun d hd => ?_, far⟩
  have m : d.1 ∈ ([0x45, 0x700, 0x703, 0x71A, 0x71B, 0x71C, 0x71D] : List UInt16) := by
    simp only [edgeCells, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  rw [k _ m]; exact x d hd

/-- His cells where he comes off. -/
theorem Gripped.lands (g : Grip r) (k : Gripped r e) (low : 0xA0 ≤ r 0xCE) (p6 : e 0x86 = 0x6B) : ∃ z ∈ sizes, Known (gripPost z 0 0x6B 2 [0xA0]) e := by
  have cells : ∀ z : UInt8 × UInt8, ∀ d ∈ gripPost z 0 0x6B 2 [0xA0], d.1 ∈ gripCellsAt := by
    intro z d hd
    simp only [gripPost, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  rcases k with k | ⟨a, b, k1, _, _, w, k4⟩
  · obtain ⟨_, sc, _, z, _, p, hp, q⟩ := g
    have x : r 0x86 = p.1 := by simpa [VS.mem] using q (0x86, .set [p.1]) (by simp [gripCells])
    have o := grips_onward p hp
    rw [k _ (by decide), x] at p6
    by_cases c : p.1 = 0x59
    · rw [c] at p6; exact absurd p6 (by decide)
    · rw [(o.2.2.1 c).1] at p6; exact absurd p6 (by decide)
  · have p7 : b 0x86 = 0x6B := (k4 _ (by decide)).symm.trans p6
    obtain ⟨z0, x67⟩ := w.left p7
    obtain ⟨z, hz, p, hp, ⟨h1, _, h3⟩, mv⟩ := w.move
    have ep : p = lastGrab := last_grab p hp (h1.symm.trans x67) (by rw [← h3, k1 _ (by decide) (by decide) (by decide)]; exact low)
    subst ep
    refine ⟨z, hz, fun d hd => ?_⟩
    rw [k4 _ (cells z d hd)]
    rcases mv with ⟨n0, _⟩ | ⟨_, post⟩
    · exact absurd z0 n0
    · exact post d (List.mem_cons_of_mem _ hd)

theorem digits_ok : (gAt last.G 0x400).sub (.set ((List.range 16).map fun n => (16 * n).toUInt8)) = true := by native_decide
theorem swift_ok : (allBytes.all fun v => decide (0x40 < v) || startClasses.any fun a => a.2.contains v) = true := by native_decide

/-- **He comes off the pole into the walk.** -/
theorem drops (m : last.Mem e) (auto : Known autos e) (sw : Swift e) {z : UInt8 × UInt8} (hz : z ∈ sizes) (q : Known (gripPost z 0 0x6B 2 [0xA0]) e)
    (fl : e 0x9F = 0) (run : e 0x783 = 0) : ∃ s xs, Walking s xs e ∧ Early 3 e := by
  have dg : e 0x400 ∈ (List.range 16).map fun n => (16 * n).toUInt8 := by simpa [VS.mem] using VS.sub_sound digits_ok (m.glob 0x400)
  obtain ⟨n, hn, e4⟩ := List.mem_map.1 dg
  have hn := List.mem_range.1 hn
  have a := List.all_eq_true.1 swift_ok _ (Play.mem_allBytes (e 0x700))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_eq_mem] at a
  obtain ⟨cl, hc, inc⟩ := a.resolve_left (by have := sw.anim; bv_decide)
  have q' {i : UInt16} {v : UInt8} (h : (i, VS.set [v]) ∈ gripPost z 0 0x6B 2 [0xA0]) : e i = v := one_of q h
  have q57 : e 0x57 = 0 := q' (by simp [gripPost])
  have q86 : e 0x86 = 0x6B := q' (by simp [gripPost])
  have early : Early 3 e := by
    refine ⟨Nat.le_refl _, .inr ⟨?_, ?_⟩⟩
    · rw [q86, ← e4, UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)]
      show 0x6B * 16 + 16 * n / 16 ≤ 0x6BF; omega
    · rw [q57]; exact Nat.le_refl _
  have rs : ∃ rs : UInt8, rs ∈ ([0, 1] : List UInt8) ∧ (if rs = 0 then VS.set [0] else upTo 0x1C 0x40).mem (e 0x703) = true := by
    rcases sw.set with h | ⟨h1, h2⟩
    · exact ⟨0, by decide, by rw [ite_eq_left rfl, h]; decide⟩
    · refine ⟨1, by decide, ?_⟩
      rw [ite_eq_right (by decide)]
      have : ∀ v ∈ allBytes, 0x1C ≤ v → v ≤ 0x40 → (upTo 0x1C 0x40).mem v = true := by native_decide
      exact this _ (Play.mem_allBytes _) h1 h2
  obtain ⟨rs, hrs, rsm⟩ := rs
  have md : e 0x45 ∈ ([1, 2] : List UInt8) := by rcases sw.dir with h | h <;> rw [h] <;> decide
  obtain ⟨k, hk, ek, far⟩ := sw.edge
  have st : ((⟨0, 0x6B, n, 0, 0, 2, e 0x45, cl.1, rs⟩ : Pacer), cl.2) ∈ startList := by
    unfold startList
    exact List.mem_flatMap.2 ⟨_, md, List.mem_flatMap.2 ⟨rs, hrs, List.mem_flatMap.2 ⟨cl, hc, List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩⟩⟩⟩
  refine ⟨⟨0, 0x6B, n, 0, 0, 2, e 0x45, cl.1, rs⟩, cl.2, ⟨List.mem_append_right _ st, fun d hd => ?_, fun d hd => ?_, ?_, ⟨k, hk, ek, by show k + 0x22 ≤ 0xC00 + 0x6B; omega⟩⟩, early⟩
  · simp only [Pacer.cells, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem (q' (by simp [gripPost]))
    · exact one_mem (q' (by simp [gripPost]))
    · exact one_mem rfl
    · exact one_mem q57
    · exact one_mem (q' (by simp [gripPost]))
    · simpa [VS.mem] using inc
    · exact rsm
    · exact one_mem (q' (by simp [gripPost]))
    · exact one_mem q86
    · exact one_mem e4.symm
    · exact one_mem (q' (by simp [gripPost]))
  · have z7 : (VS.set [0, 1]).mem (e 0x754) = true ∧ (VS.set [0, 4]).mem (e 0x714) = true := by
      have a1 : e 0x754 = z.1 := q' (by simp [gripPost])
      have a2 : e 0x714 = z.2 := q' (by simp [gripPost])
      have : ∀ z ∈ sizes, (VS.set [0, 1]).mem z.1 = true ∧ (VS.set [0, 4]).mem z.2 = true := by decide
      rw [a1, a2]; exact this z hz
    have on : (gAt last.G 0x74E).sub (.set [1]) = true := by native_decide
    simp only [bodyCells, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem (q' (by simp [gripPost]))
    · exact auto (0x70B, .set [0]) (by simp)
    · exact VS.sub_sound on (m.glob 0x74E)
    · exact one_mem run
    · exact z7.1
    · exact z7.2
  · exact .block rfl (show 0x6B < 0x6D by decide) (q' (by simp [gripPost])) fl (.inr rfl)
end

#print axioms pole_frame
#print axioms drops
end Smb.Level.Surface.Home
