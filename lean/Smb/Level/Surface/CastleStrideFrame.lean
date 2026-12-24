import Smb.Level.Surface.CastlePoleHead
import Smb.Level.Surface.CastleStrideHead
import Smb.Level.Surface.CastleStrideTail
import Smb.Level.Surface.CastleStridePace
import Smb.Level.Surface.CastleStrideRun
import Smb.Level.Surface.CastleLoads
import Smb.Level.Surface.CastlePhase

/-!
# A frame of the walk behind the pole

`stride_frame`: a frame from `Walking` with the map and the loader (`World`) is paused, or it moves `$77F` and he has made one of the steps of `Pacer.next`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Map (Known)

/-! ## The timers, with `$77F` -/

structure StrideDown (r r' : Ram) : Prop where
  phase : r' 0x77F = phaseTick (r 0x77F)
  down : PoleDown r r'

section
attribute [local irreducible] last
def strideDown : Joint last where
  cut := timersCut
  eff := StrideDown
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [timersCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpre
    have at_ : At 0x8100 0xFC c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have ta := Area.casesAt last_phase (List.mem_map.2 ⟨c.p.ram 0x77F, Play.mem_allBytes _, rfl⟩) at_ fl
      (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) f.mem
    have tb := Area.casesAt pole_783 (List.mem_map.2 ⟨c.p.ram 0x783, Play.mem_allBytes _, rfl⟩) at_ fl
      (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) f.mem
    have tc := Area.casesAt pole_789 (List.mem_map.2 ⟨c.p.ram 0x789, Play.mem_allBytes _, rfl⟩) at_ fl
      (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) f.mem
    have all := ta.both (tb.both tc List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc) List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.1.here.pc
    refine (all.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    rintro c' ⟨⟨_, p1⟩, ⟨q, p2⟩, _, p3⟩
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 q fun d hd => absurd hd List.not_mem_nil⟩, ⟨?_, ?_, ?_, q.same⟩,
      fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩
    · simpa [VS.mem] using p1 _ (List.mem_singleton.2 rfl)
    · simpa [VS.mem] using p2 _ (List.mem_singleton.2 rfl)
    · simpa [VS.mem] using p3 _ (List.mem_singleton.2 rfl)
end

/-! ## The three stations of a first half -/

def threeOf (w : Follow) (J : Joint last) : List (Station last) := [(.must, pauseJoint last last_limits, w), (.gate, strideDown, w), (.must, J, w)]
def strideEnd : List (Station last) := [(.must, countJ, strideTail)]

/-- From the start of the frame to his routine. -/
structure Down (w : Follow) (r x : Ram) : Prop where
  phase : (0x77F : UInt16) ∈ w.held → x 0x77F = phaseTick (r 0x77F)
  t783 : (0x783 : UInt16) ∈ w.held → x 0x783 = lower (r 0x783)
  t789 : (0x789 : UInt16) ∈ w.held → x 0x789 = lower (r 0x789)
  same : ∀ a ∈ w.held, a < 0x800 → inRanges clockRanges a = false → x a = r a

theorem Down.of {w : Follow} {r p d x : Ram} (s1 : w.Still r p) (e : StrideDown p d) (s2 : w.Still d x) : Down w r x where
  phase h := by rw [s2.1 _ h, e.phase, s1.1 _ h]
  t783 h := by rw [s2.1 _ h, e.down.t783, s1.1 _ h]
  t789 h := by rw [s2.1 _ h, e.down.t789, s1.1 _ h]
  same a h l c := by rw [s2.1 _ h, e.down.same a l c, s1.1 _ h]

variable {w : Follow} {J : Joint last} {r s e : Ram}

theorem three_needs (h : ∀ x, Down w r x → J.need x) : Needs2 w (threeOf w J) r := by
  refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
  have e : b = a := e
  subst e
  refine ⟨fun e => (by cases e), fun p s' => ⟨trivial, fun d down => ?_⟩⟩
  exact ⟨fun e => (by cases e), fun q s'' => ⟨h q (.of (s.trans s') down s''), fun _ _ => trivial⟩⟩

theorem three_halt (t : Trip true false w (effs2 (threeOf w J)) r e) : w.Still r e := by
  rcases t with t | t | ⟨a, b, s, k, t⟩
  · cases t.1
  · cases t.1
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s', down, t⟩
  · cases t.1
  · exact s.trans t.2.2
  rcases t with t | t | ⟨x, y, s'', w, t⟩
  · cases t.1
  · cases t.1
  · cases t.1

theorem three_through (t : Trip false true w (effs2 (threeOf w J)) r s) : ∃ x y, Down w r x ∧ J.eff x y ∧ w.Still y s := by
  rcases t with t | t | ⟨a, b, s1, k, t⟩
  · cases t.1
  · cases t.1
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s2, down, t⟩
  · cases t.1
  · cases t.2.1
  rcases t with t | t | ⟨x, y, s3, w, t⟩
  · cases t.1
  · cases t.1
  exact ⟨x, y, .of (s1.trans s2) down s3, w, t.2⟩

/-! ## What stays around him -/

/-- The blocks at rest, the map, and the loader short of the pole's columns. -/
structure World (r : Ram) : Prop where
  idle : Known idle r
  way : Known way r
  count : Counting r

theorem idle_keep {r e : Ram} (h : Known idle r) (k : ∀ a ∈ sceneCells, e a = r a) : Known idle e := by
  intro d hd
  have m : d.1 ∈ sceneCells := by
    simp only [idle, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp [sceneCells, wayHeld]
  rw [k _ m]; exact h d hd
theorem way_in {a : UInt16} (h : a ∈ wayHeld) : a ∈ sceneCells := List.mem_append_right _ h
theorem loader_in {a : UInt16} (h : a ∈ loaderCells) : a ∈ sceneCells := way_in (List.mem_append_left _ (List.mem_append_right _ h))
theorem due_in : (0x73D : UInt16) ∈ sceneCells := by simp [sceneCells, wayHeld]

theorem World.same (h : World r) (k : ∀ a ∈ sceneCells, e a = r a) (p : e 0x86 = r 0x86) : World e :=
  ⟨idle_keep h.idle k, way_same h.way fun a ha => k a (way_in ha), h.count.keep (fun a ha => k a (loader_in ha)) (k _ due_in) p⟩

/-- His cells, but for the lock. -/
def hisAt : List UInt16 := 0x77F :: gripCellsAt.filter (· != 0x723) ++ airCells
/-- What the second half leaves, the lock too. -/
def tailAt : List UInt16 := 0x77F :: gripCellsAt ++ airCells
theorem his_in : ∀ a ∈ hisAt, a ∈ tailAt := by decide
theorem his_load : ∀ a ∈ tailAt, a < 0x800 ∧ inRanges loadRanges a = false := by
  have : (tailAt.all fun a => decide (a < 0x800) && !inRanges loadRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
theorem his_tail : ∀ a ∈ tailAt, a ∈ strideTail.held := fun _ ha => List.mem_append_left _ ha

section
attribute [local irreducible] last poleMap way loaderCells walkList startList falls beside

theorem in_tail {a : UInt16} (h : a ∈ wayHeld) : a ∈ strideTail.held := List.mem_append_right _ h

/-- **The second half** keeps his cells, the lock too, and the world. -/
theorem tail_keeps (h : World s) (t : Trip true true strideTail (effs2 strideEnd) s e) : (∀ i ∈ tailAt, e i = s i) ∧ World e := by
  rcases t with t | t | ⟨u, v, s1, j, t⟩
  · cases t.1
  · cases t.1
  have j : MapStep u v := j
  have s2 : strideTail.Still v e := t.2
  have k1 : ∀ a ∈ wayHeld, u a = s a := fun a ha => s1.1 a (in_tail ha)
  have k2 : ∀ a ∈ wayHeld, e a = v a := fun a ha => s2.1 a (in_tail ha)
  have spare {l : Cells} (h : (l.all fun d => decide (d.1 < 0x800) && !inRanges loadRanges d.1) = true) : ∀ d ∈ l, v d.1 = u d.1 := by
    intro d hd
    have := List.all_eq_true.1 h d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact j.same _ this.1 this.2
  refine ⟨fun i hi => (s2.1 i (his_tail i hi)).trans ((j.same i (his_load i hi).1 (his_load i hi).2).trans (s1.1 i (his_tail i hi))), ?_, ?_, ?_⟩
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
  · refine j.goes.keep (fun a ha => k2 a (List.mem_append_left _ (List.mem_append_right _ ha))) (k2 _ (by simp [wayHeld])) (s2.1 _ (his_tail _ (by decide)))

/-- What the tail asks for. -/
theorem tail_needs (h : World s) : Needs2 strideTail strideEnd s := by
  refine ⟨fun e => (by cases e), fun a st => ⟨?_, fun _ _ => trivial⟩⟩
  exact h.count.keep (fun a ha => st.1 a (in_tail (List.mem_append_left _ (List.mem_append_right _ ha)))) (st.1 _ (in_tail (by simp [wayHeld]))) (st.1 _ (his_tail _ (by decide)))

/-! ## `Walking` from frame to frame -/

abbrev autos : Cells := [(0x0E, .set [5]), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])]

theorem Walking.same {s : Pacer} {xs : List UInt8} (h : Walking s xs r) (k : ∀ a ∈ hisAt, a ≠ 0x77F → a ≠ 0x783 → a ≠ 0x789 → e a = r a)
    (t : e 0x783 = r 0x783 ∨ e 0x783 = lower (r 0x783)) : Walking s xs e := by
  have z : e 0x783 = 0 := by
    have o : r 0x783 = 0 := one_of h.body (by simp [bodyCells])
    rcases t with t | t <;> rw [t, o]
    rfl
  refine ⟨h.state, fun d hd => ?_, fun d hd => ?_, ?_, ?_⟩
  · have m : d.1 ∈ hisAt ∧ d.1 ≠ 0x77F ∧ d.1 ≠ 0x783 ∧ d.1 ≠ 0x789 := by
      simp only [Pacer.cells, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
    rw [k _ m.1 m.2.1 m.2.2.1 m.2.2.2]; exact h.cells d hd
  · by_cases c : d.1 = 0x783
    · have : d = (0x783, .set [0]) := by
        simp only [bodyCells, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd c (by decide)
      rw [this]; exact one_mem z
    · have m : d.1 ∈ hisAt ∧ d.1 ≠ 0x77F ∧ d.1 ≠ 0x789 := by
        simp only [bodyCells, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
      rw [k _ m.1 m.2.1 c m.2.2]; exact h.body d hd
  · have a1 := k 0xCE (by decide) (by decide) (by decide) (by decide)
    have a2 := k 0x9F (by decide) (by decide) (by decide) (by decide)
    have a3 := k 0x433 (by decide) (by decide) (by decide) (by decide)
    have a4 := k 0x70A (by decide) (by decide) (by decide) (by decide)
    cases h.height with
    | block x1 x2 x3 x4 x5 => exact .block x1 x2 (a1.trans x3) (a2.trans x4) (x5.imp_left a3.trans)
    | ground x1 x2 x3 x4 => exact .ground x1 x2 (a1.trans x3) (a2.trans x4)
    | air f x1 x2 x3 x4 x5 x6 x7 x8 => exact .air f x1 x2 x3 (a1.trans x4) (a2.trans x5) (a3.trans x6) (a4.trans x7) x8
  · obtain ⟨n, hn, x, far⟩ := h.edge
    refine ⟨n, hn, fun d hd => ?_, far⟩
    have m : d.1 ∈ hisAt ∧ d.1 ≠ 0x77F ∧ d.1 ≠ 0x783 ∧ d.1 ≠ 0x789 := by
      simp only [edgeCells, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
    rw [k _ m.1 m.2.1 m.2.2.1 m.2.2.2]; exact x d hd

theorem moved_state {s t : Pacer} {xs : List UInt8} (h : (s, xs) ∈ paces) (ht : t ∈ s.next) (px : t.px < 0xC3) : (t, [t.xa]) ∈ paces := by
  have m : t ∈ walkList := by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨s', hs, e⟩ := List.mem_map.1 h
      cases e
      have := List.all_eq_true.1 (List.all_eq_true.1 walk_closed _ (List.mem_append_right _ hs)) t ht
      simp only [Bool.or_eq_true, decide_eq_true_eq, Std.HashSet.contains_ofList, List.contains_eq_mem] at this
      exact this.resolve_left (by omega)
    · have := List.all_eq_true.1 (List.all_eq_true.1 start_closed _ h) t ht
      simpa only [Std.HashSet.contains_ofList, List.contains_eq_mem, decide_eq_true_eq] using this
  exact List.mem_append_left _ (List.mem_map.2 ⟨t, m, rfl⟩)

theorem next_px {s t : Pacer} (ht : t ∈ s.next) : t.px = s.moved.px := by
  unfold Pacer.next at ht; dsimp only at ht
  split at ht
  · rw [List.mem_singleton.1 ht]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl

theorem edges_mem {n : Nat} : n ∈ edges ↔ 0xBD9 ≤ n ∧ n ≤ 0xCA1 := by
  unfold edges
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    have := List.mem_range.1 hi; omega
  · intro h
    exact List.mem_map.2 ⟨n - 0xBD9, List.mem_range.2 (by omega), by omega⟩

theorem Moved.walking {s t : Pacer} {xs : List UInt8} {a b : Ram} (h : (s, xs) ∈ paces) (m : Moved s a b t) (px : s.moved.px < 0xC3) : Walking t [t.xa] b := by
  have p := next_px m.next
  refine ⟨moved_state h m.next (by omega), m.cells, m.body, m.height, ?_⟩
  obtain ⟨n, hn, u, _, e, f1, f2, _⟩ := m.edge
  have := edges_mem.1 hn
  exact ⟨n + u, edges_mem.2 (by omega), e, by omega⟩

/-! ## His routine as a joint -/

structure StrideStep (s : Pacer) (r r' : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges strideRanges a = false → r' a = r a
  move : ∃ t, Moved s r r' t

theorem height_low {s : Pacer} (h : Height s r) : r 0xCE ∈ ups 0xA0 0xB0 := by
  cases h with
  | block _ _ x _ _ => rw [x]; decide
  | ground _ _ x _ => rw [x]; decide
  | air f _ _ x y _ _ _ _ =>
    have : ∀ f ∈ falls, f.y ∈ ups 0xA0 0xB0 := by native_decide
    rw [y]; exact this f x

def strideJ (s : Pacer) (xs : List UInt8) (room : s.moved.px < 0xC3) : Joint last where
  cut := strideCut
  eff := StrideStep s
  need r := Walking s xs r ∧ Known way r ∧ (r 0x73D).toNat < 160
  sound := by
    intro x c hpc hpre f n
    have hh := f.hold
    simp only [strideCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xB0E9 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : Known (autoCells 5 1) c.p.ram := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    obtain ⟨wk, wy, due⟩ := n
    refine (stride_go at_ fl f.mem auto wk wy due room).mono ?_
    rintro c' ⟨a, t, m⟩
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a fun d hd => ?_⟩, ⟨a.same, t, m⟩, fun i hi => ?_⟩
    · have wt := m.walking wk.state room
      have st := (walk_fact wt.state).2.2.2.2.2.2.2.2.2.2.2
      simp only [strideNew, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem m.engine
      · have : c'.p.ram 0x1D = t.st.toUInt8 := st_cell m.cells
        dsimp only
        rw [this]; rcases st with e | e <;> rw [e] <;> decide
      · exact m.cells (0x6D, .set [0x0C]) (by simp [Pacer.cells])
      · exact m.cells (0xB5, .set [1]) (by simp [Pacer.cells])
      · simpa [VS.mem] using height_low m.height
      · exact m.body (0x490, .set [0xFF]) (by simp [bodyCells])
    · exact a.same i (by revert i; decide) (by revert i; decide)

theorem walk_kinds (s : Pacer) (xs : List UInt8) (room : s.moved.px < 0xC3) : last.Kinds strideWatch stWay (0xAEF6, lastWay) strideHead (threeOf strideHead (strideJ s xs room)) strideTail strideEnd where
  start := last_strideStart
  gate := ⟨_, last_strideGate⟩
  head := ⟨_, last_strideHead⟩
  tail := ⟨_, last_strideTail⟩
  within := stride_within
  ext := Area.routine last_loader
  low := last_low

/-! ## The frame -/

theorem in_his {a : UInt16} (h : a ∈ hisAt) : a ∈ strideHead.held := by
  unfold hisAt at h; unfold strideHead; exact List.mem_append_left _ (List.mem_append_left _ h)
theorem in_world {a : UInt16} (h : a ∈ sceneCells) : a ∈ strideHead.held := by
  rcases List.mem_append.1 h with h | h
  · unfold strideHead; exact List.mem_append_left _ (List.mem_append_right _ h)
  · unfold strideHead; exact List.mem_append_right _ h

theorem his_clock : ∀ a ∈ hisAt, a ≠ 0x77F → a ≠ 0x783 → a ≠ 0x789 → a < 0x800 ∧ inRanges clockRanges a = false := by decide
theorem scene_stride : ∀ a ∈ sceneCells, a ≠ 0x73D → a < 0x800 ∧ inRanges strideRanges a = false := by
  have : (sceneCells.all fun a => a == 0x73D || decide (a < 0x800) && !inRanges strideRanges a) = true := by native_decide
  intro a ha n; simpa [n] using List.all_eq_true.1 this a ha

/-- What he was in front of his routine. -/
theorem Walking.down {s : Pacer} {xs : List UInt8} {x : Ram} (h : Walking s xs r) (d : Down strideHead r x) : Walking s xs x :=
  h.same (fun a ha n1 n2 n3 => d.same a (in_his ha) (his_clock a ha n1 n2 n3).1 (his_clock a ha n1 n2 n3).2) (.inr (d.t783 (in_his (by decide))))
theorem World.down {x : Ram} (h : World r) (d : Down strideHead r x) : World x :=
  h.same (fun a ha => d.same a (in_world ha) (scene_keep ha).1 (scene_keep ha).2.1) (d.same _ (in_his (by decide)) (by decide) (by decide))

theorem px_of {s : Pacer} {xs : List UInt8} (h : Walking s xs r) : (r 0x86).toNat = s.px := by
  have a : r 0x86 = s.px.toUInt8 := one_of h.cells (by simp [Pacer.cells])
  rw [a]; exact UInt8.toNat_ofNat_of_lt' (by have := (walk_fact h.state).2.1; show _ < 256; omega)
theorem World.due (h : World r) : (r 0x73D).toNat < 160 := by
  obtain ⟨a, i, g⟩ := h.count
  have := g.due; omega

/-- The scroll does not go further than he. -/
theorem World.moved {s t : Pacer} {xs : List UInt8} {x y : Ram} (h : World x) (wk : Walking s xs x) (room : s.moved.px < 0xC3) (m : Moved s x y t)
    (k : ∀ a, a < 0x800 → inRanges strideRanges a = false → y a = x a) : World y := by
  have wt := m.walking wk.state room
  have p := next_px m.next
  have e1 := px_of wk
  have e2 := px_of wt
  have low := (walk_fact wk.state).1
  have old {a : UInt16} (ha : a ∈ sceneCells) (n : a ≠ 0x73D) : y a = x a := k a (scene_stride a ha n).1 (scene_stride a ha n).2
  obtain ⟨n, _, u, _, _, _, f2, f3⟩ := m.edge
  have ld : ∀ a ∈ loaderCells, a ≠ 0x73D := by
    have : (loaderCells.all fun a => a != 0x73D) = true := by native_decide
    intro a ha; exact bne_iff_ne.1 (List.all_eq_true.1 this a ha)
  have wd : ∀ d ∈ Home.way, d.1 ≠ 0x73D := by
    have : (Home.way.all fun d => d.1 != 0x73D) = true := by native_decide
    intro a ha; exact bne_iff_ne.1 (List.all_eq_true.1 this a ha)
  refine ⟨fun d hd => ?_, fun d hd => ?_, by omega, ?_⟩
  · have i : d.1 ∈ sceneCells ∧ d.1 ≠ 0x73D := by
      simp only [Home.idle, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> refine ⟨by simp [sceneCells, wayHeld], by decide⟩
    rw [old i.1 i.2]; exact h.idle d hd
  · rw [old (way_in (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩))) (wd d hd)]; exact h.way d hd
  · exact h.count.2.scrolled (u := u) (fun a ha => old (loader_in ha) (ld a ha)) f3 (by omega) (by omega)

/-- A frame of the walk. -/
inductive Strode (s : Pacer) (xs : List UInt8) (r e : Ram) : Prop
  | paused : e 0x77F = r 0x77F → (∀ a ∈ hisAt, e a = r a) → Walking s xs e → Strode s xs r e
  | moved {t : Pacer} : e 0x77F = phaseTick (r 0x77F) → t ∈ s.next → t.px < 0xC3 → Walking t [t.xa] e → Strode s xs r e

/-- **One frame of the walk.** -/
theorem stride_frame {s : Pacer} {xs : List UInt8} {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (auto : Known autos c.p.ram)
    (wd : World c.p.ram) (wk : Walking s xs c.p.ram) (room : s.moved.px < 0xC3) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ World r ∧ Known autos r ∧ r 0x759 = c.p.ram 0x759 ∧ Strode s xs c.p.ram r) c' := by
  have start : ∀ d ∈ stWay, d.2.mem (c.p.ram d.1) = true := by
    intro d hd
    simp only [stWay, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | ((hd | hd) | hd) | hd
    · exact auto _ (by simp)
    · exact coins d hd
    · exact auto d (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact .inr hd)
    · exact wd.idle d hd
    · exact wd.way d hd
  -- behind the first half
  have went {e : Ram} (t : Trip false true strideHead (effs2 (threeOf strideHead (strideJ s xs room))) c.p.ram e) :
      World e ∧ Known autos e ∧ e 0x759 = c.p.ram 0x759 ∧ ∃ t, e 0x77F = phaseTick (c.p.ram 0x77F) ∧ t ∈ s.next ∧ t.px < 0xC3 ∧ Walking t [t.xa] e := by
    obtain ⟨x, y, d, eff, st⟩ := three_through t
    obtain ⟨same, t, m⟩ : StrideStep s x y := eff
    have wx := wk.down d
    have w1 := (wd.down d).moved wx room m same
    have k : ∀ a ∈ hisAt, e a = y a := fun a ha => st.1 a (in_his ha)
    have old {a : UInt16} (ha : a ∈ hisAt) (n1 : a ≠ 0x77F) (n2 : a ≠ 0x783) (n3 : a ≠ 0x789) (hw : inRanges strideRanges a = false) : e a = c.p.ram a := by
      have b := his_clock a ha n1 n2 n3
      rw [k a ha, same a b.1 hw, d.same a (in_his ha) b.1 b.2]
    refine ⟨w1.same (fun a ha => st.1 a (in_world ha)) (k _ (by decide)), fun d' hd => ?_, old (by decide) (by decide) (by decide) (by decide) (by decide), t, ?_, m.next, ?_,
      (m.walking wx.state room).same (fun a ha _ _ _ => k a ha) (.inl (k _ (by decide)))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact one_mem ((k _ (by decide)).trans m.engine)
      · dsimp only
        rw [old (by decide) (by decide) (by decide) (by decide) (by decide)]; exact auto (0x70B, .set [0]) (by simp)
      · dsimp only
        rw [old (by decide) (by decide) (by decide) (by decide) (by decide)]; exact auto (0x746, .set [0]) (by simp)
      · dsimp only
        rw [old (by decide) (by decide) (by decide) (by decide) (by decide)]; exact auto (0x747, .set [0]) (by simp)
    · rw [k _ (by decide), same _ (by decide) (by decide)]; exact d.phase (in_his (by decide))
    · rw [next_px m.next]; exact room
  have x := (walk_kinds s xs room).route he start (three_needs fun x d => ⟨wk.down d, (wd.down d).way, (wd.down d).due⟩) fun _ _ _ t => tail_needs (went t).1
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  refine ⟨n1, { e with ram := ⟨e.ram.1, ?_⟩ }⟩
  rcases e.ram.2 with t | ⟨s1, _, t, t'⟩
  · have st := three_halt t
    have k : ∀ a ∈ hisAt, c'.p.ram a = c.p.ram a := fun a ha => st.1 a (in_his ha)
    refine ⟨wd.same (fun a ha => st.1 a (in_world ha)) (k _ (by decide)), fun d hd => ?_, k _ (by decide), .paused (k _ (by decide)) k (wk.same (fun a ha _ _ _ => k a ha) (.inl (k _ (by decide))))⟩
    have m : d.1 ∈ hisAt := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
    rw [k _ m]; exact auto d hd
  · obtain ⟨w1, a1, u1, t, p1, t1, t2, t3⟩ := went t
    obtain ⟨k, w2⟩ := tail_keeps w1 t'
    have k : ∀ a ∈ hisAt, c'.p.ram a = s1 a := fun a ha => k a (his_in a ha)
    refine ⟨w2, fun d hd => ?_, (k _ (by decide)).trans u1, .moved ((k _ (by decide)).trans p1) t1 t2 (t3.same (fun a ha _ _ _ => k a ha) (.inl (k _ (by decide))))⟩
    have m : d.1 ∈ hisAt := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
    rw [k _ m]; exact a1 d hd
end

#print axioms stride_frame
end Smb.Level.Surface.Home
