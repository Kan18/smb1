import Smb.Level.Surface.CastleWayHead
import Smb.Level.Surface.CastleWayTail
import Smb.Level.Surface.CastleOnto
import Smb.Level.Play.Sinks

/-!
# A frame on the pole keeps the map

`way_run`: a frame from `OnPole` is one of the steps of `Gripped`, and behind it the loader is at `Loading` again, no block bounces and `way` still stands.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play
open Map (Known)

def wayStations : List (Station last) :=
  [(.must, pauseJoint last last_limits, wayHead), (.gate, poleDown, wayHead), (.must, holdJoint, wayHead)]
def wayEnd : List (Station last) := [(.must, mapLoadJ, wayTail)]

theorem way_kinds : last.Kinds wayWatch stWay (0xAEF6, lastWay) wayHead wayStations wayTail wayEnd where
  start := last_wayStart
  gate := ⟨_, last_wayGate⟩
  head := ⟨_, last_wayHead⟩
  tail := ⟨_, last_wayTail⟩
  within := way_within
  ext := Area.routine last_loader
  low := last_low

theorem loose_mem {l : List (UInt16 × VS)} {r r' : Ram} (h : Loose l r r') {d : UInt16 × VS} (hd : d ∈ l) (k : d.2.mem (r d.1) = true) : d.2.mem (r' d.1) = true := by
  rcases h d hd with e | e
  · rw [e]; exact k
  · exact e

/-- What the frames behind the grab keep, but for him. -/
structure Scene (r : Ram) : Prop where
  idle : Known idle r
  loading : Loading r
  way : Known way r

/-- The cells of `Scene` that no part of the first half touches. -/
def sceneCells : List UInt16 := [0x26, 0x27] ++ wayHeld
theorem scene_spare : (sceneCells.all fun a => decide (a < 0x800) && !inRanges clockRanges a && !inRanges holdRanges a) = true := by native_decide
theorem scene_keep {a : UInt16} (h : a ∈ sceneCells) : a < 0x800 ∧ inRanges clockRanges a = false ∧ inRanges holdRanges a = false := by
  simpa [and_assoc] using List.all_eq_true.1 scene_spare a h
theorem own_cells : ((List.range (Map.final + 1)).all fun i => (Map.own i).all fun d => loaderCells.contains d.1) = true := by native_decide
theorem way_spare : (way.all fun d => decide (d.1 < 0x800) && !inRanges loadRanges d.1) = true := by native_decide
theorem idle_spare : (idle.all fun d => decide (d.1 < 0x800) && !inRanges loadRanges d.1) = true := by native_decide
theorem pole_way : (poleMap.all fun d => Map.tells way d) = true := by native_decide

theorem Scene.map {r : Ram} (s : Scene r) : MapAt r := fun d hd => Map.tells_mem (List.all_eq_true.1 pole_way d hd) s.way

theorem Loading.same {r e : Ram} (h : Loading r) (k : ∀ a ∈ wayHeld, e a = r a) : Loading e := by
  obtain ⟨i, g⟩ := h
  have k73 : e 0x73D = r 0x73D := k _ (by simp [wayHeld])
  refine ⟨i, g.from81, fun d hd => ?_, by rw [k73]; exact g.due, by rw [k73]; exact g.room⟩
  have c : d.1 ∈ loaderCells := by
    have := List.all_eq_true.1 (List.all_eq_true.1 own_cells i (List.mem_range.2 (by have := g.room; omega))) d hd
    simpa using this
  rw [k _ (List.mem_append_left _ (List.mem_append_right _ c))]; exact g.own d hd
theorem way_same {r e : Ram} (h : Known way r) (k : ∀ a ∈ wayHeld, e a = r a) : Known way e := fun d hd => by
  rw [k _ (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩))]; exact h d hd

section
attribute [local irreducible] last poleMap way loaderCells

theorem in_scene {a : UInt16} (h : a ∈ sceneCells) : a ∈ wayHead.held := List.mem_append_right _ h
theorem in_grip {a : UInt16} (h : a ∈ gripHead.held) : a ∈ wayHead.held := List.mem_append_left _ h
theorem grip_still {r e : Ram} (h : wayHead.Still r e) : gripHead.Still r e := ⟨fun a ha => h.1 a (in_grip ha), fun d hd => absurd hd List.not_mem_nil⟩

theorem way_needs {r : Ram} (g : Grip r) : Needs2 wayHead wayStations r := by
  refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
  have e : b = a := e
  subst e
  refine ⟨fun e => (by cases e), fun p s' => ⟨trivial, fun d down => ?_⟩⟩
  refine ⟨fun e => (by cases e), fun q s'' => ⟨?_, fun _ _ => trivial⟩⟩
  obtain ⟨k, _, t, m⟩ := down_of (grip_still (s.trans s')) down (grip_still s'')
  exact g.move k (by rw [t]; exact lower_le g.1) fun d hd => by rw [m d hd]; exact g.map d hd

/-- The first half leaves the scene alone. -/
theorem scene_head {g e : Bool} {r s : Ram} (t : Trip g e wayHead (effs2 wayStations) r s) : ∀ a ∈ sceneCells, s a = r a := by
  refine Trip.inv (fun x => ∀ a ∈ sceneCells, x a = r a) (fun m' hm x y st q => ?_) (fun j hj x y ef q => ?_) t fun _ _ => rfl
  · have hm : m' = wayHead := by simpa [wayStations, effs2] using hm
    subst hm
    exact fun a ha => (st.1 a (in_scene ha)).trans (q a ha)
  · simp only [wayStations, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · have ef : y = x := ef
      subst ef; exact q
    · have ef : PoleDown x y := ef
      exact fun a ha => (ef.same a (scene_keep ha).1 (scene_keep ha).2.1).trans (q a ha)
    · have ef : HoldStep x y := ef
      exact fun a ha => (ef.same a (scene_keep ha).1 (scene_keep ha).2.2).trans (q a ha)

theorem gripped_in {i : UInt16} (h : i ∈ gripCellsAt) : i ∈ wayHead.held := in_grip (List.mem_append_left _ h)
/-- A frame that ends in the first half does nothing to him: a pause. -/
theorem way_halt {r e : Ram} (t : Trip true false wayHead (effs2 wayStations) r e) : Gripped r e := by
  rcases t with t | t | ⟨a, b, s, k, t⟩
  · cases t.1
  · cases t.1
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s', down, t⟩
  · cases t.1
  · have q := s.trans t.2.2
    exact .inl fun i hi => q.1 i (gripped_in hi)
  rcases t with t | t | ⟨x, y, s'', w, t⟩
  · cases t.1
  · cases t.1
  · cases t.1
/-- And one that does not is a step of his routine. -/
theorem way_moves {r s e : Ram} (t : Trip false true wayHead (effs2 wayStations) r s) (tail : ∀ i ∈ gripCellsAt, e i = s i) : Gripped r e := by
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
  have w : HoldStep x y := w
  have down : PoleDown p d := down
  have s4 : wayHead.Still y s := t.2
  obtain ⟨k1, k2, k3, _⟩ := down_of (grip_still (s1.trans s2)) down (grip_still s3)
  exact .inr ⟨x, y, k1, k2, k3, w, fun i hi => (tail i hi).trans (s4.1 i (gripped_in hi))⟩

/-- The second half keeps his cells and the scene. -/
theorem scene_tail {s e : Ram} (h : Scene s) (t : Trip true true wayTail (effs2 wayEnd) s e) : (∀ i ∈ gripCellsAt, e i = s i) ∧ Scene e := by
  have old {a : UInt16} (h : a ∈ wayHeld) : a ∈ wayTail.held := List.mem_append_right _ h
  rcases t with t | t | ⟨u, v, s1, j, t⟩
  · cases t.1
  · cases t.1
  have j : LoadStep u v := j
  have s2 : wayTail.Still v e := t.2
  have k1 : ∀ a ∈ wayHeld, u a = s a := fun a ha => s1.1 a (old ha)
  have k2 : ∀ a ∈ wayHeld, e a = v a := fun a ha => s2.1 a (old ha)
  have grip : ∀ i ∈ gripCellsAt, i < 0x800 ∧ inRanges loadRanges i = false := by
    have : (gripCellsAt.all fun i => decide (i < 0x800) && !inRanges loadRanges i) = true := by native_decide
    intro i hi; simpa using List.all_eq_true.1 this i hi
  have spare {l : Cells} (h : (l.all fun d => decide (d.1 < 0x800) && !inRanges loadRanges d.1) = true) : ∀ d ∈ l, v d.1 = u d.1 := by
    intro d hd
    have := List.all_eq_true.1 h d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact j.same _ this.1 this.2
  refine ⟨fun i hi => ?_, ?_, j.goes.same k2, ?_⟩
  · have a : i ∈ wayTail.held := List.mem_append_left _ hi
    exact (s2.1 i a).trans ((j.same i (grip i hi).1 (grip i hi).2).trans (s1.1 i a))
  · have two : ∀ d ∈ ([(0x26, .set [0]), (0x27, .set [0])] : Cells), d ∈ idle ∧ d ∈ wayTail.loose := by
      intro d hd; exact ⟨List.mem_append_left [(0x3EC, VS.set [0]), (0x3ED, .set [0])] hd, hd⟩
    intro d hd
    rcases List.mem_append.1 (show d ∈ ([(0x26, .set [0]), (0x27, .set [0])] : Cells) ++ [(0x3EC, .set [0]), (0x3ED, .set [0])] from hd) with hd | hd
    · have x1 : d.2.mem (u d.1) = true := loose_mem s1.2 (two d hd).2 (h.idle d (two d hd).1)
      have x2 : d.2.mem (v d.1) = true := by rw [spare idle_spare d (two d hd).1]; exact x1
      exact loose_mem s2.2 (two d hd).2 x2
    · have c : d.1 ∈ wayHeld := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> simp [wayHeld]
      have i : d ∈ idle := List.mem_append_right [(0x26, VS.set [0]), (0x27, .set [0])] hd
      rw [k2 _ c, spare idle_spare d i, k1 _ c]; exact h.idle d i
  · refine way_same (r := v) (fun d hd => ?_) k2
    rw [spare way_spare d hd]
    exact way_same h.way k1 d hd

/-- Between two frames on the pole: he holds it, `$0E` = 5, nothing is due yet, and the scene is as it was. -/
structure OnPole (r : Ram) : Prop where
  grip : Grip r
  scene : Scene r
  auto : Known [(0x0E, .set [5]), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] r

theorem auto_keep {r e : Ram} (h : Known [(0x0E, .set [5]), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] r) (k : Gripped r e) :
    Known [(0x0E, .set [5]), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] e := by
  have keep (a : UInt16) (ha : a ∈ ([0x0E, 0x70B, 0x746, 0x747] : List UInt16)) : e a = r a := by
    have c : ∀ a ∈ ([0x0E, 0x70B, 0x746, 0x747] : List UInt16), a ∈ gripCellsAt ∧ a ≠ 0x783 ∧ a ≠ 0x789 ∧ a < 0x800 ∧ inRanges holdRanges a = false := by decide
    have c := c a ha
    rcases k with k | ⟨x, y, k1, _, _, w, k2⟩
    · exact k a c.1
    · exact (k2 a c.1).trans ((w.same a c.2.2.2.1 c.2.2.2.2).trans (k1 a c.1 c.2.1 c.2.2.1))
  intro d hd
  have m : d.1 ∈ ([0x0E, 0x70B, 0x746, 0x747] : List UInt16) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  rw [keep _ m]; exact h d hd

/-- **One frame on the pole**, for the abstract walk: it ends in play, `$0E` stays 5 and `$746` 0, the scene stays, and either he still holds the pole or he is off
it at pixel `$C6B`. -/
theorem way_run {push : Bool} {ground sure : Nat} {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (h : OnPole c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ Gripped c.p.ram r ∧ Scene r ∧
      Known [(0x0E, .set [5]), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] r ∧
      ((Stroll push ground (stroller sure c.p.ram) (stroller sure r) ∧ OnPole r) ∨ (Stroll push ground (stroller sure c.p.ram) (stroller ground r) ∧ Dropped r))) c' := by
  have start : ∀ d ∈ stWay, d.2.mem (c.p.ram d.1) = true := by
    intro d hd
    simp only [stWay, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | ((hd | hd) | hd) | hd
    · exact h.auto _ (by simp)
    · exact coins d hd
    · exact h.auto d (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact .inr hd)
    · exact h.scene.idle d hd
    · exact h.scene.way d hd
  have scene {s : Ram} (k : ∀ a ∈ sceneCells, s a = c.p.ram a) : Scene s := by
    have k' : ∀ a ∈ wayHeld, s a = c.p.ram a := fun a ha => k a (List.mem_append_right _ ha)
    refine ⟨fun d hd => ?_, h.scene.loading.same k', way_same h.scene.way k'⟩
    have m : ∀ d ∈ idle, d.1 ∈ [0x26, 0x27] ++ wayHeld := by
      intro d hd
      simp only [idle, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp [wayHeld]
    rw [k _ (m d hd)]; exact h.scene.idle d hd
  have x := way_kinds.route he start (way_needs h.grip) fun s _ _ t => by
    refine ⟨fun e => (by cases e), fun a st => ⟨?_, fun _ _ => trivial⟩⟩
    exact (scene (scene_head t)).loading.same fun a ha => st.1 a (List.mem_append_right _ ha)
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  have both : Gripped c.p.ram c'.p.ram ∧ Scene c'.p.ram := by
    rcases e.ram.2 with t | ⟨s, _, t, t'⟩
    · exact ⟨way_halt t, scene (scene_head t)⟩
    · obtain ⟨k1, k2⟩ := scene_tail (scene (scene_head t)) t'
      exact ⟨way_moves t k1, k2⟩
  have auto := auto_keep h.auto both.1
  refine ⟨n1, { e with ram := ⟨e.ram.1, both.1, both.2, auto, ?_⟩ }⟩
  rcases both.1.stroll (push := push) (ground := ground) (sure := sure) h.grip both.2.map with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨a, b, both.2, auto⟩
  · exact .inr ⟨a, b⟩
end

#print axioms way_run
end Smb.Level.Surface.Home
