import Smb.Level.Pipe.SizeKit
import Smb.Level.Play.CountedFrame

/-!
# A frame of small Mario in normal control does not change his size

`Area.SizeChecks.frame`: from normal control with `$756` at 0 a run leaves `$753` and `$754` as they are; and if he is in normal control or on his
way down a pipe behind it, `$756` is still 0.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.Opening33 (X readX)

/-! ## Stations that say more -/

/-- Each of the second stations says at least as much as the first one at its place. -/
def Finer : List (Kind × (Ram → Ram → Prop) × Follow) → List (Kind × (Ram → Ram → Prop) × Follow) → Prop
  | [], [] => True
  | s :: es, s' :: es' => (s.1 = s'.1 ∧ (∀ x y, s'.2.1 x y → s.2.1 x y) ∧ ∀ x y, s'.2.2.Still x y → s.2.2.Still x y) ∧ Finer es es'
  | _, _ => False

theorem Trip.coarser {g e : Bool} : ∀ {m m' : Follow} {es es' : List (Kind × (Ram → Ram → Prop) × Follow)} {r r' : Ram},
    (∀ x y, m'.Still x y → m.Still x y) → Finer es es' → Trip g e m' es' r r' → Trip g e m es r r'
  | _, _, [], [], _, _, hm, _, t => ⟨t.1, hm _ _ t.2⟩
  | _, _, [], _ :: _, _, _, _, f, _ => f.elim
  | _, _, _ :: _, [], _, _, _, f, _ => f.elim
  | _, _, _ :: _, _ :: _, _, _, hm, ⟨⟨h1, h2, h3⟩, f⟩, t => by
    rcases t with ⟨k, t⟩ | ⟨k, g, t⟩ | ⟨a, b, t1, t2, t⟩
    · exact .inl ⟨h1.trans k, Trip.coarser hm f t⟩
    · exact .inr (.inl ⟨h1.trans k, g, hm _ _ t⟩)
    · exact .inr (.inr ⟨a, b, hm _ _ t1, h2 _ _ t2, Trip.coarser h3 f t⟩)

/-- The second stations need no more than the first. -/
def Easier {A : Area} : List (Station A) → List (Station A) → Prop
  | [], [] => True
  | j :: js, j' :: js' => (∀ x, j.2.1.need x → j'.2.1.need x) ∧ Easier js js'
  | _, _ => False

theorem Needs2.finer {A : Area} : ∀ {m m' : Follow} {js js' : List (Station A)} {r : Ram},
    (∀ x y, m'.Still x y → m.Still x y) → Finer (effs2 js) (effs2 js') → Easier js js' → Needs2 m js r → Needs2 m' js' r
  | _, _, [], [], _, _, _, _, _ => True.intro
  | _, _, [], _ :: _, _, _, f, _, _ => f.elim
  | _, _, _ :: _, [], _, _, f, _, _ => f.elim
  | _, _, _ :: _, _ :: _, _, hm, ⟨⟨h1, h2, h3⟩, f⟩, ⟨e, es⟩, ⟨n, k⟩ =>
    ⟨fun o => Needs2.finer hm f es (n (h1.trans o)), fun a ha =>
      ⟨e a (k a (hm _ _ ha)).1, fun b hb => Needs2.finer h3 f es ((k a (hm _ _ ha)).2 b (h2 _ _ hb))⟩⟩

theorem holds_less {m : Follow} {r r' : Ram} (h : (sizeHolds m).Still r r') : m.Still r r' :=
  ⟨fun a ha => h.1 a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)), h.2⟩

theorem runs_finer {A : Area} : ∀ js : List (Station A), Finer (effs2 js) (effs2 (sizeRuns js))
  | [] => True.intro
  | _ :: js => ⟨⟨rfl, fun _ _ h => h, fun _ _ h => holds_less h⟩, runs_finer js⟩
theorem runs_easier {A : Area} : ∀ js : List (Station A), Easier js (sizeRuns js)
  | [] => True.intro
  | _ :: js => ⟨fun _ h => h, runs_easier js⟩

/-! ## The frame -/

/-- The two cells. -/
def Sizes (v w : UInt8) (r : Ram) : Prop := r 0x753 = v ∧ r 0x754 = w

section
variable {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {v w : UInt8} {r r' : Ram}

theorem sizes_same (e : ∀ a ∈ [0x753, 0x754], r' a = r a) (h : Sizes v w r) : Sizes v w r' :=
  ⟨(e _ (by decide)).trans h.1, (e _ (by decide)).trans h.2⟩
theorem sizes_holds {m : Follow} (s : (sizeHolds m).Still r r') : Sizes v w r → Sizes v w r' :=
  sizes_same fun a ha => s.1 a (List.mem_append_left m.held ha)

theorem size_head {g : Bool} (t : Trip g (!g) (sizeHolds waiting) (effs2 k.sizeHead) r r') : Sizes v w r → Sizes v w r' := by
  refine Trip.inv (Sizes v w) (fun m' hm x y s => ?_) (fun e he x y s => ?_) t
  · simp only [effs2, Area.Kit.sizeHead, sizeRuns, List.map_map, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | ⟨_, _, rfl⟩ <;> exact sizes_holds s
  · simp only [effs2, Area.Kit.sizeHead, sizeRuns, Area.Kit.runs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · have s : y = x := s
      rw [s]; exact id
    · have s : Counted x y := s
      exact sizes_same fun a ha => s.2 a (by revert a; decide)
    · have s : Stepped x y := s
      exact sizes_same fun a ha => s.same a (by revert a; decide) (by revert a; decide)
    · exact sizes_same fun a ha => k.aim_eff _ _ s a (by revert a; decide)
    · exact sizes_same fun a ha => (k.sink_eff _ _ s).2.2 a (by revert a; decide) (by revert a; decide)
    · have s : Push.Pushed x y := s
      exact sizes_same fun a ha => s.1 a (by revert a; decide)

theorem size_tail (h : A.loadKeeps (0x753 :: 0x754 :: loadAll) = true) (t : Trip true true (sizeHolds openMode) (effs2 (k.sizeTail h)) r r') :
    Sizes v w r → Sizes v w r' := by
  refine Trip.inv (Sizes v w) (fun m' hm x y s => ?_) (fun e he x y s => ?_) t
  · simp only [effs2, Area.Kit.sizeTail, sizeRuns, List.map_map, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | ⟨_, _, rfl⟩ <;> exact sizes_holds s
  · simp only [effs2, Area.Kit.sizeTail, sizeRuns, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · have s : Struck _ x y := s
      exact sizes_same fun a ha => s.2.2.2.2.1 a (by revert a; decide) (by revert a; decide) (by revert a; decide) (by revert a; decide)
    · have s : Struck _ x y := s
      exact sizes_same fun a ha => s.2.2.2.2.1 a (by revert a; decide) (by revert a; decide) (by revert a; decide) (by revert a; decide)
    · have s : y = x := s.1
      rw [s]; exact id
    · exact sizes_same fun a ha => s.2 a (List.mem_append_left loadAll ha)

/-- Behind the tail `$756` is 0, or he has died or grows. -/
theorem size_open (h : A.loadKeeps (0x753 :: 0x754 :: loadAll) = true) (t : Trip true true (sizeHolds openMode) (effs2 (k.sizeTail h)) r r') :
    r' 0x756 = 0 ∨ r' 0x0E ∈ [6, 9, 0xB] := by
  have last {m : Follow} {x : Ram} (t : Trip true true m (effs2 (sizeRuns [(.must, factJoint A k.lim 0xAF6D smallAlts, foes [0x70B, 0x756] []),
      (.must, k.sizeLoad h, foes [0x70B, 0x756] [])])) x r') : r' 0x756 = 0 ∨ r' 0x0E ∈ [6, 9, 0xB] := by
    obtain ⟨a, b, _, h2, t⟩ := t.must
    obtain ⟨c, d, h3, h4, t⟩ := t.must
    have h2 : b = a ∧ ∃ l ∈ smallAlts, ∀ c ∈ l, c.2.mem (a c.1) = true := h2
    obtain ⟨rfl, l, hl, f⟩ := h2
    have e {i : UInt16} (hi : i ∈ [0x756, 0x0E]) : r' i = b i := by
      have h5 := holds_less t.2
      have h3 := holds_less h3
      have k1 : ∀ i ∈ [(0x756 : UInt16), 0x0E], i ∈ (foes [0x70B, 0x756] []).held := by decide
      have k2 : ∀ i ∈ [(0x756 : UInt16), 0x0E], i ∈ (0x753 : UInt16) :: 0x754 :: loadAll := by decide
      rw [h5.1 i (k1 i hi), h4.2 i (k2 i hi), h3.1 i (k1 i hi)]
    rw [e (by decide), e (by decide)]
    simp only [smallAlts, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact .inl (by simpa [VS.mem] using f _ List.mem_cons_self)
    · exact .inr (by simpa [VS.mem] using f _ List.mem_cons_self)
  rcases Trip.opt t with t | ⟨_, _, _, _, t⟩ <;> rcases Trip.opt t with t | ⟨_, _, _, _, t⟩ <;> exact last t

/-- **A frame of small Mario in normal control.** -/
theorem Area.SizeChecks.frame {F : Nat → X → Nat → Prop} {N n b l : Nat} (S : A.SizeChecks k) (K : A.Checks k) (R : Runner k.lane N F)
    (hN : 40 * 256 + 640 * N + 1024 ≤ 37120 + k.lane * 256) (hn : n < N) {c c' : Plan.Core} (he : Entry A.Between c) (B : Calm F n c.p.ram)
    (z : c.p.ram 0x756 = 0) (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) {m : Nat}
    (t : Tick A.spec c m c') :
    c'.p.ram 0x753 = c.p.ram 0x753 ∧ c'.p.ram 0x754 = c.p.ram 0x754 ∧ (c'.p.ram 0x756 = 0 ∨ c'.p.ram 0x0E ∈ [6, 9, 0xB]) := by
  have kd : A.Kinds sizeCells stOpen (0xAEF6, lastOpen k.downs) (sizeHolds waiting) k.sizeHead (sizeHolds openMode) (k.sizeTail S.keeps) :=
    ⟨S.start, S.gate, S.head, S.tail, by decide, K.ext, K.low⟩
  have dk := k.dry _ he.ram.mem
  have size : c.p.ram 0x70B = 0 := B.run.elim (·.size) (·.size)
  have truck {s : Ram} (t : Trip false true (sizeHolds waiting) (effs2 k.sizeHead) c.p.ram s) : Truck k.watch A.listEnd (b + 3) s0 (l + 3) s := by
    have t : Trip false true waiting (effs2 (k.runs k.incJ k.moveJ [0x756])) c.p.ram s := t.coarser (fun _ _ => holds_less) (runs_finer _)
    rcases B.run with h | h
    · refine (Kit.back_head (t.coarser (fun _ _ h => h) ?_) T hl B.hale h B.engine).1
      have mv (x y : Ram) (h : (moving [0x756]).Still x y) : (moving []).Still x y :=
        ⟨fun a ha => h.1 a (by simp only [moving, List.append_nil] at ha ⊢; exact List.mem_append_left _ ha), h.2⟩
      exact ⟨⟨rfl, fun _ _ h => h, fun _ _ h => h⟩, ⟨rfl, fun _ _ h => h, fun _ _ h => h⟩, ⟨rfl, fun _ _ h => h, mv⟩, ⟨rfl, fun _ _ h => h, mv⟩,
        ⟨rfl, fun _ _ h => h, mv⟩, ⟨rfl, fun _ _ h => h, mv⟩, True.intro⟩
    · exact (Kit.open_head R hn t T hl B.hale h B.engine dk).1
  have fine : Finer (effs2 k.tailOpen) (effs2 (k.sizeTail S.keeps)) := by
    refine ⟨⟨rfl, fun _ _ h => h, fun _ _ => holds_less⟩, ⟨rfl, fun _ _ h => h, fun _ _ => holds_less⟩, ⟨rfl, fun x y h => ?_, fun _ _ => holds_less⟩,
      ⟨rfl, fun x y h => ⟨h.1, fun a ha => h.2 a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))⟩, fun _ _ => holds_less⟩, True.intro⟩
    obtain ⟨h1, l, hl, f⟩ := h
    refine ⟨h1, ?_⟩
    simp only [smallAlts, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨_, List.mem_cons_self, f⟩
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun d hd => ?_⟩
      rw [List.mem_singleton.1 hd]
      have := f _ List.mem_cons_self
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      exact .inr this
  have st : ∀ d ∈ stOpen, d.2.mem (c.p.ram d.1) = true := by
    simp only [stOpen, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl | rfl) <;> simp [VS.mem, B.engine, B.timer, size, z]
  obtain ⟨_, x⟩ := kd.route he st
    ((Kit.need_count hN hn T hl B.hale size B.engine (ex := [0x756]) (by simp) (B.run.imp (·.pot) fun h => ⟨F, R, h, dk⟩)).finer
      (fun _ _ => holds_less) (runs_finer _) (runs_easier _))
    fun s _ _ t => (Kit.need_open hb (truck t)).finer (fun _ _ => holds_less) fine
      ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, True.intro⟩
  obtain ⟨_, e⟩ := x m c' t
  have q : Sizes (c.p.ram 0x753) (c.p.ram 0x754) c.p.ram := ⟨rfl, rfl⟩
  rcases e.ram.2 with t | ⟨s, _, t1, t2⟩
  · have g := gate_end (t.coarser (m := waiting) (es := effs2 (k.runs k.incJ k.moveJ [0x756])) (fun _ _ => holds_less) (runs_finer _)) (by simp)
    have q := size_head (g := true) t q
    exact ⟨q.1, q.2, .inl ((g.1 0x756 (by decide)).trans z)⟩
  · have q := size_tail S.keeps t2 (size_head (g := false) t1 q)
    exact ⟨q.1, q.2, size_open S.keeps t2⟩
end

#print axioms Area.SizeChecks.frame
end Smb.Level.Play
