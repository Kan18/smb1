import Smb.Level.Play.Phase

/-!
# One frame of every kind

What the heads and the tails of `Frames` do to the invariant `Before` and to the loader's and the screen's bounds (`Truck`).
`Area.Checks.frame` puts them together: from `Before F n` every run of the handler goes well, and leads to `Before F (n + 1)`.
Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (X readX)

/-- For the tails that do not go on in normal control from the start. -/
def never : Nat → X → Nat → Prop := fun _ _ _ => False

theorem Before.of_never {F : Nat → X → Nat → Prop} {n : Nat} {r : Ram} (h : Before never n r) : Before F n r := by
  rcases h with h | h | ⟨g, h | h | ⟨_, h⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨g, .inl h⟩)
  · exact .inr (.inr ⟨g, .inr (.inl h)⟩)
  · exact (h.run _ (.inl rfl)).elim

/-! ## Quiet stretches -/

/-- Nothing moves him, the loader stands, and the phase's cells are kept, with those of `ex`. -/
structure Quiet (ex : List UInt16) (r r' : Ram) : Prop where
  drift : Drift r r'
  load : ∀ a ∈ loading.held, r' a = r a
  keep : ∀ a ∈ [9, 0x0E, 0x747] ++ ex, r' a = r a

theorem foes_quiet {ex : List UInt16} {lo : Cells} {r r' : Ram} (h : (foes ex lo).Still r r') : Quiet ex r r' :=
  ⟨foes_drift h, foes_load h, fun a ha => h.1 a (by
    simp only [foes, List.mem_append] at ha ⊢
    rcases ha with ha | ha
    · exact .inl (.inr ((by decide : ∀ a ∈ ([9, 0x0E, 0x747] : List UInt16), a ∈ ([9, 0x0E, 0x747, 0x6DE] : List UInt16)) a ha))
    · exact .inr ha)⟩

theorem Quiet.trans {ex : List UInt16} {a b c : Ram} (h : Quiet ex a b) (h' : Quiet ex b c) : Quiet ex a c :=
  ⟨h.drift.trans h'.drift, fun i hi => (h'.load i hi).trans (h.load i hi), fun i hi => (h'.keep i hi).trans (h.keep i hi)⟩

theorem Quiet.less {ex ex' : List UInt16} {a b : Ram} (h : Quiet ex a b) (e : ∀ i ∈ ex', i ∈ ex) : Quiet ex' a b :=
  ⟨h.drift, h.load, fun i hi => h.keep i (by
    rcases List.mem_append.1 hi with hi | hi
    · exact List.mem_append_left _ hi
    · exact List.mem_append_right _ (e i hi))⟩

theorem Quiet.tells {ex : List UInt16} (hB : 0x70B ∈ ex) {a b : Ram} (h : Quiet ex a b) : ∀ i ∈ tells, b i = a i := by
  intro i hi
  simp only [Play.tells, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact h.keep _ (by simp)
  · exact h.keep _ (by simp)
  · exact h.keep _ (by simp)
  · exact h.keep _ (List.mem_append_right _ hB)

theorem Quiet.before {ex : List UInt16} (hB : 0x70B ∈ ex) {n : Nat} {a b : Ram} (q : Quiet ex a b) (h : Before never n a)
    (hD : a 0x70B = 0 ∨ 0x70D ∈ ex) (eB : b 0x756 = a 0x756 ∨ b 0x756 = 0 ∨ a 0x0E ≠ 0xB) : Before never n b :=
  h.drift q.drift (q.tells hB) (hD.imp id fun h => q.keep _ (List.mem_append_right _ h)) (.inl fun _ h => h) eB

section
variable {w : Prop} {A : Area} {s0 top : Nat} {k : A.Kit s0 top} {F : Nat → X → Nat → Prop} {n b s l : Nat} {ex : List UInt16} {lo lo0 : Cells} {r r' : Ram}

/-- The effect of the loader's cut. -/
abbrev LoadEff (A : Area) (r r' : Ram) : Prop := Loaded A.listEnd A.lastCol r r' ∧ ∀ a ∈ loadAll, r' a = r a

/-- The last part of a tail: the loader, and the way to `$8178`. -/
theorem load_end (hex : ∀ a ∈ ex, a ∈ loadAll) (hb : w → b < 16 * A.lastCol)
    (t : Trip true true (foes ex lo0) [(.must, LoadEff A, foes ex lo)] r r') (T : Truck w A.listEnd b s l r) :
    Drift r r' ∧ Truck w A.listEnd b s l r' ∧ ∀ a ∈ [9, 0x0E, 0x747] ++ ex, r' a = r a := by
  obtain ⟨x, y, h1, ⟨h2, h3⟩, h4⟩ := t.must
  have q1 := foes_quiet h1
  have q2 := foes_quiet h4.2
  have dr : Drift x y := .of_same fun a ha => h3 a (by revert a; decide)
  refine ⟨(q1.drift.trans dr).trans q2.drift, ((T.congr q1.load).loaded hb h2).congr q2.load, fun a ha => ?_⟩
  rw [q2.keep a ha, h3 a ?_, q1.keep a ha]
  rcases List.mem_append.1 ha with ha | ha
  · exact (by decide : ∀ a ∈ ([9, 0x0E, 0x747] : List UInt16), a ∈ loadAll) a ha
  · exact hex a ha

/-- Where he can only get small, he does or stays as he was. -/
theorem shrunk {m : Follow} (h : (0x756, VS.set [0]) ∈ m.loose) (s : m.Still r r') : r' 0x756 = r 0x756 ∨ r' 0x756 = 0 :=
  (s.2 _ h).imp id fun k => by simpa [VS.mem] using k
theorem shrunk_trans {a b c : Ram} (h : b 0x756 = a 0x756 ∨ b 0x756 = 0) (h' : c 0x756 = b 0x756 ∨ c 0x756 = 0) : c 0x756 = a 0x756 ∨ c 0x756 = 0 := by
  rcases h' with h' | h'
  · rcases h with h | h
    · exact .inl (h'.trans h)
    · exact .inr (h'.trans h)
  · exact .inr h'
theorem load_small (h0 : (0x756, VS.set [0]) ∈ lo0) (h1 : (0x756, VS.set [0]) ∈ lo)
    (t : Trip true true (foes ex lo0) [(.must, LoadEff A, foes ex lo)] r r') : r' 0x756 = r 0x756 ∨ r' 0x756 = 0 := by
  obtain ⟨x, y, s1, ⟨_, h3⟩, s2⟩ := t.must
  exact shrunk_trans (shrunk (List.mem_append_right _ h0) s1) (shrunk_trans (.inl (h3 _ (by decide))) (shrunk (List.mem_append_right _ h1) s2.2))

theorem mem_small : ((0x756, VS.set [0]) : UInt16 × VS) ∈ small := List.mem_singleton.2 rfl
theorem dead_small : ((0x756, VS.set [0]) : UInt16 × VS) ∈ dead.loose := List.mem_cons_of_mem _ mem_small

/-- What an injury or a power-up does. -/
theorem struck {vs : List UInt8} (h : Struck vs r r') : Drift r r' ∧ (∀ a ∈ loading.held, r' a = r a) ∧ r' 0x0E ∈ vs ∧ r' 0x747 = 0xFF ∧
    ∀ a ∈ [9, 0x70B, 0x70D, 0x756], r' a = r a := by
  obtain ⟨h1, h2, h3, _, h5, _⟩ := h
  have o {a : UInt16} (g : a ≠ 0x0E ∧ a ≠ 0x1D ∧ a ≠ 0x747 ∧ a ≠ 0x775) : r' a = r a := h5 a g.1 g.2.1 g.2.2.1 g.2.2.2
  refine ⟨⟨fun a ha => o (by revert a; decide), .inl (o (by decide)), fun c hc => ?_⟩, fun a ha => o (by revert a; decide), h1, h2,
    fun a ha => o (by revert a; decide)⟩
  simp only [airs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact .inl (o (by decide))
  · exact .inl (o (by decide))
  · right; rcases h3 with e | e <;> simp [VS.mem, e]

/-! ## The tails -/

/-- A tail with at most one death before the loader. -/
theorem tail_run (h0 : (0x756, VS.set [0]) ∈ lo0 ∨ r 0x0E ≠ 0xB) (h1 : (0x756, VS.set [0]) ∈ lo) (hB : 0x70B ∈ ex) (hex : ∀ a ∈ ex, a ∈ loadAll) (hb : w → b < 16 * A.lastCol)
    (t : Trip true true (foes ex lo0) [(.opt, Struck [0xB], foes ex lo), (.must, LoadEff A, foes ex lo)] r r')
    (T : Truck w A.listEnd b s l r) (h : Before never n r) (hD : r 0x70B = 0 ∨ 0x70D ∈ ex) :
    Before never n r' ∧ Truck w A.listEnd b s l r' := by
  rcases t.opt with t | ⟨x, y, s1, h2, t⟩
  · obtain ⟨d, T', e⟩ := load_end hex hb t T
    refine ⟨h.drift d (fun a ha => ?_) (hD.imp id fun h => e _ (List.mem_append_right _ h)) (.inl fun _ h => h) ?_, T'⟩
    · simp only [tells, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact e _ (by simp)
      · exact e _ (by simp)
      · exact e _ (by simp)
      · exact e _ (List.mem_append_right _ hB)
    · rcases h0 with h0 | h0
      · exact (load_small h0 h1 t).imp id .inl
      · exact .inr (.inr h0)
  · have q1 := foes_quiet s1
    obtain ⟨_, l2, e2, _⟩ := struck h2
    obtain ⟨_, T', e⟩ := load_end hex hb t ((T.congr q1.load).congr l2)
    have eB : y 0x0E = 0xB := by simpa using e2
    exact ⟨.inr (.inl ⟨(e _ (by simp)).trans eB, (load_small h1 h1 t).elim (fun e => e.trans (h2.2.2.2.2.2 eB)) id⟩), T'⟩

theorem ex2 : ∀ a ∈ ([0x70B, 0x70D] : List UInt16), a ∈ loadAll := by decide
theorem ex1 : ∀ a ∈ ([0x70B] : List UInt16), a ∈ loadAll := by decide
theorem exS : ∀ a ∈ ([0x70B, 0x756] : List UInt16), a ∈ loadAll := by decide

theorem Stopped.settle (h : Stopped SizeMid n r) (e : r 0x70B = 0 ∨ r 9 &&& 3 ≠ 0) : Stopped Size n r := by
  have g {t : Nat} (s : SizeMid t r) : Size t r := by
    rcases s with s | ⟨s1, s2, s3, s4⟩
    · exact .inl s
    · rcases e with e | e
      · exact .inl e
      · rw [ite_eq_right e] at s3; exact .inr ⟨s1, s2, s3, s4⟩
  rcases h with ⟨a, b, c, s⟩ | h | ⟨a, b, c, s⟩
  · exact .inl ⟨a, b, c, g s⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨a, b, c, g s⟩)

/-- At the enemies in an interruption: he may have fallen out of the screen. -/
def Halfway (n : Nat) (r : Ram) : Prop := Down r ∨ Hale r ∧ Stopped SizeMid n r

theorem Halfway.settle (h : Halfway n r) (e : r 0x70B = 0 ∨ r 9 &&& 3 ≠ 0) : Before never n r :=
  h.imp id fun h => .inr ⟨h.1, .inl (h.2.settle e)⟩

theorem Kit.still_tail (t : Trip true true (foes [0x70B] small) (effs2 k.tailStill) r r') (T : Truck k.watch A.listEnd b s l r) (hb : k.watch → b < 16 * A.lastCol)
    (h : Halfway n r) (z : r 0x70B = 0) : Before never n r' ∧ Truck k.watch A.listEnd b s l r' :=
  tail_run (.inl mem_small) mem_small (by decide) ex1 hb t T (h.settle (.inl z)) (.inl z)

theorem Kit.size_tail (t : Trip true true (foes [0x70B, 0x70D] small) (effs2 k.tailSize) r r') (T : Truck k.watch A.listEnd b s l r) (hb : k.watch → b < 16 * A.lastCol)
    (h : Halfway n r) (z : r 9 &&& 3 ≠ 0) : Before never n r' ∧ Truck k.watch A.listEnd b s l r' :=
  tail_run (.inl mem_small) mem_small (by decide) ex2 hb t T (h.settle (.inr z)) (.inr (by decide))

theorem Kit.anim_tail (t : Trip true true (foes [0x70B, 0x70D] small) (effs2 k.tailAnim) r r') (T : Truck k.watch A.listEnd b s l r) (hb : k.watch → b < 16 * A.lastCol)
    (h : Halfway n r) : Before never n r' ∧ Truck k.watch A.listEnd b s l r' := by
  obtain ⟨x, y, h1, ⟨g1, g2, g3, g4⟩, t⟩ := Trip.must t
  have q1 := foes_quiet h1
  have o {a : UInt16} (e : a ≠ 0x70B ∧ a ≠ 0x70D) : y a = x a := g4 a e.1 e.2
  have ly : ∀ a ∈ loading.held, y a = x a := fun a ha => o (by revert a; decide)
  have dy : Drift x y := .of_same fun a ha => o (by revert a; decide)
  refine tail_run (.inl mem_small) mem_small (by decide) ex2 hb t ((T.congr q1.load).congr ly) ?_ (.inr (by decide))
  have ky {a : UInt16} (ha : a ∈ ([9, 0x0E, 0x747] : List UInt16)) : y a = r a :=
    (o (by revert a; decide)).trans (q1.keep a (List.mem_append_left _ ha))
  have eB : x 0x70B = r 0x70B := q1.keep _ (by decide)
  have eD : x 0x70D = r 0x70D := q1.keep _ (by decide)
  have r9 : r 9 &&& 3 = 0 := by rw [← q1.keep 9 (by decide)]; exact g1
  have rB : r 0x70B = 1 := eB ▸ g2
  have g {t : Nat} (z : SizeMid t r) : Size t y := by
    rcases z with z | ⟨_, z2, z3, z4⟩
    · rw [z] at rB; cases rB
    · rcases g3 with ⟨d1, d2, d3⟩ | ⟨_, _, d3⟩
      · refine .inr ⟨d3, by rw [ky (by decide)]; exact z2, ?_, ?_⟩
        · rw [ky (a := 9) (by decide), ky (a := 0x747) (by decide), d2, eD, r9]
          rw [ite_eq_left r9] at z3
          rw [eD] at d1
          have := UInt8.lt_iff_toNat_lt.1 d1
          have e9 : (9 : UInt8).toNat = 9 := rfl
          have e1 : (1 : UInt8).toNat = 1 := rfl
          have e0 : (0 : UInt8).toNat = 0 := rfl
          rw [UInt8.toNat_add]
          omega
        · rw [d2]
          have := UInt8.lt_iff_toNat_lt.1 d1
          have e9 : (9 : UInt8).toNat = 9 := rfl
          have e1 : (1 : UInt8).toNat = 1 := rfl
          rw [UInt8.toNat_add]
          omega
      · exact .inl d3
  rcases h with h | ⟨ha, h⟩
  · exact .inl (h.congr (ky (by decide)))
  have d := q1.drift.trans dy
  refine .inr (.inr ⟨d.hale ha, .inl ?_⟩)
  unfold Stopped
  rw [ky (a := 0x0E) (by decide), ky (a := 0x747) (by decide)]
  rcases h with ⟨a, b, c, s⟩ | ⟨a, b, c, s⟩ | ⟨a, b, c, s⟩
  · exact .inl ⟨a, b, c.drift d, g s⟩
  · rw [s] at rB; cases rB
  · exact .inr (.inr ⟨a, b, c.drift d, g s⟩)

/-- At the enemies with no interruption, but one that has just begun may be under way behind it. -/
theorem fresh {vs : List UInt8} (hv : ∀ v ∈ vs, v = 9 ∨ v = 0xA ∧ 37120 ≤ l ∨ v = 0xB ∨ v = 0xC) (h : Struck vs r r')
    (g : Hale r) (p : Pot l n r) (z : r 0x70B = 0) : Before never n r' := by
  obtain ⟨d, _, e1, e2, e3⟩ := struck h
  have zB : r' 0x70B = 0 := (e3 _ (by decide)).trans z
  have p := p.drift d
  unfold Pot at p
  have ff : (0xFF : UInt8).toNat = 255 := rfl
  rcases hv _ e1 with e | ⟨e, hl⟩ | e | e
  · refine .inr (.inr ⟨d.hale g, .inl (.inl ⟨e, ?_, ?_, .inl zB⟩)⟩)
    · rw [e2, ff]; decide
    · unfold Pot; rw [e2, ff]; omega
  · refine .inr (.inr ⟨d.hale g, .inl (.inr (.inr ⟨e, ?_, ?_, .inl zB⟩))⟩)
    · rw [e2, ff]; decide
    · unfold Pot hurtCost; rw [e2, ff, ite_eq_left (by decide)]; omega
  · exact .inr (.inl ⟨e, h.2.2.2.2.2 e⟩)
  · refine .inr (.inr ⟨d.hale g, .inl (.inr (.inl ⟨e, ?_, ?_, zB⟩))⟩)
    · rw [e2, ff]; decide
    · unfold Pot; rw [e2, ff]; omega

theorem Kit.back_tail (t : Trip true true (foes [0x70B] []) (effs2 k.tailBack) r r') (T : Truck k.watch A.listEnd b s l r) (hb : k.watch → b < 16 * A.lastCol)
    (g : Hale r) (h : Back n r) (h8 : Down r ∨ r 0x0E = 8) : Before never n r' ∧ Truck k.watch A.listEnd b s l r' := by
  rcases Trip.opt t with t | ⟨x, y, h1, h2, t⟩
  · exact tail_run (.inr (by rcases h8 with (e | e) | e <;> rw [e] <;> decide)) mem_small (by decide) ex1 hb t T (h8.imp id fun h8 => .inr ⟨g, .inr (.inl ⟨h8, h⟩)⟩) (.inl h.size)
  · have q1 := foes_quiet h1
    obtain ⟨_, l2, _, _, e3⟩ := struck h2
    have zx : x 0x70B = 0 := (q1.keep _ (by decide)).trans h.size
    refine tail_run (.inl mem_small) mem_small (by decide) ex1 hb t ((T.congr q1.load).congr l2)
      (fresh (l := 37120) (by decide) h2 (q1.drift.hale g) (h.pot.drift q1.drift) zx) (.inl ((e3 _ (by decide)).trans zx))

theorem Kit.open_tail {N : Nat} (R : Runner k.lane N F) (t : Trip true true openMode (effs2 k.tailOpen) r r') (T : Truck k.watch A.listEnd b s l r) (hb : k.watch → b < 16 * A.lastCol)
    (g : Hale r) (h : Open F n r) (h8 : Down r ∨ r 0x0E = 8) : Before F n r' ∧ Truck k.watch A.listEnd b s l r' := by
  -- from the last mark on
  have fin_ {m : Follow} {x : Ram} (hm : m = openMode ∨ m = struckMode)
      (t : Trip true true m [(.must, fun r r' => r' = r ∧ ∃ l ∈ openAlts, ∀ c ∈ l, c.2.mem (r c.1) = true, foes [0x70B, 0x756] []),
      (.must, LoadEff A, foes [0x70B, 0x756] [])] x r') (T : Truck k.watch A.listEnd b s l x) :
      Drift x r' ∧ Truck k.watch A.listEnd b s l r' ∧ (∀ a ∈ tells, r' a = x a) ∧ (r' 0x756 = 0 ∨ r' 0x0E ∈ ([3, 6, 9, 0xB] : List UInt8)) ∧
        (m = struckMode → x 0x756 = 0 → r' 0x756 = 0) := by
    obtain ⟨y, z, h1, ⟨e, al, hal, hc⟩, t⟩ := t.must
    subst e
    have q1 : Quiet [0x70B] x z := by rcases hm with rfl | rfl <;> exact foes_quiet h1
    obtain ⟨d, T', e⟩ := load_end exS hb t (T.congr q1.load)
    refine ⟨q1.drift.trans d, T', fun a ha => ?_, ?_, fun hm z0 => ?_⟩
    · simp only [tells, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> exact (e _ (by decide)).trans (q1.keep _ (by decide))
    · simp only [openAlts, List.mem_cons, List.not_mem_nil, or_false] at hal
      rcases hal with rfl | rfl
      · left
        rw [e _ (by decide)]
        simpa [VS.mem] using hc _ (List.mem_singleton.2 rfl)
      · right
        rw [e _ (by decide)]
        simpa [VS.mem] using hc _ (List.mem_singleton.2 rfl)
    · subst hm
      rw [e _ (by decide)]
      exact (shrunk (List.mem_append_right _ mem_small) h1).elim (fun e => e.trans z0) id
  -- a death, or none, before it
  have mid {m : Follow} {x : Ram} (hm : m = openMode ∨ m = struckMode)
      (t : Trip true true m ((.opt, Struck [0xB], struckMode) :: [(.must, fun r r' => r' = r ∧ ∃ l ∈ openAlts, ∀ c ∈ l, c.2.mem (r c.1) = true, foes [0x70B, 0x756] []),
      (.must, LoadEff A, foes [0x70B, 0x756] [])]) x r') (T : Truck k.watch A.listEnd b s l x) :
      Truck k.watch A.listEnd b s l r' ∧ (r' 0x0E = 0xB ∧ r' 0x756 = 0 ∨ Drift x r' ∧ (∀ a ∈ tells, r' a = x a) ∧
        (r' 0x756 = 0 ∨ r' 0x0E ∈ ([3, 6, 9, 0xB] : List UInt8)) ∧ (m = struckMode → x 0x756 = 0 → r' 0x756 = 0)) := by
    rcases t.opt with t | ⟨y, z, h1, h2, t⟩
    · obtain ⟨d, T', e⟩ := fin_ hm t T
      exact ⟨T', .inr ⟨d, e⟩⟩
    · have q1 : Quiet [0x70B] x y := by rcases hm with rfl | rfl <;> exact foes_quiet h1
      obtain ⟨_, l2, e2, _⟩ := struck h2
      obtain ⟨_, T', e, _, f⟩ := fin_ (.inr rfl) t ((T.congr q1.load).congr l2)
      have zB : z 0x0E = 0xB := by simpa using e2
      exact ⟨T', .inl ⟨(e 0x0E (by decide)).trans zB, f rfl (h2.2.2.2.2.2 zB)⟩⟩
  rcases Trip.opt t with t | ⟨x, y, h1, h2, t⟩
  · obtain ⟨T', e | ⟨d, e, f, _⟩⟩ := mid (.inl rfl) t T
    · exact ⟨.inr (.inl e), T'⟩
    refine ⟨?_, T'⟩
    have eE := e 0x0E (by decide)
    rcases h8 with h8 | h8
    · exact .inl (h8.congr eE)
    · have f := f.resolve_right (by rw [eE, h8]; decide)
      refine .inr (.inr ⟨d.hale g, .inr (.inr ⟨eE.trans h8, h.drift d fun a ha => ?_⟩)⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact e _ (by decide)
      · exact e _ (by decide)
      · exact f.trans h.star.symm
  · have q1 := foes_quiet h1
    obtain ⟨_, l2, _, _, e3⟩ := struck h2
    have zx : x 0x70B = 0 := (q1.keep _ (by decide)).trans h.size
    have p : Pot 0 n r := R.slow (h.run _ (.inl rfl))
    have B := fresh (l := 0) (by decide) h2 (q1.drift.hale g) (p.drift q1.drift) zx
    obtain ⟨T', e | ⟨d, e, _, f⟩⟩ := mid (.inr rfl) t ((T.congr q1.load).congr l2)
    · exact ⟨.inr (.inl e), T'⟩
    · refine ⟨(B.drift d e (.inl ((e3 _ (by decide)).trans zx)) (.inl fun _ h => h) ?_).of_never, T'⟩
      by_cases yB : y 0x0E = 0xB
      · exact .inr (.inl (f rfl (h2.2.2.2.2.2 yB)))
      · exact .inr (.inr yB)

theorem Kit.dies_tail (t : Trip true true dead (effs2 k.tailDies) r r') (T : Truck k.watch A.listEnd b s l r) (hb : k.watch → b < 16 * A.lastCol)
    (h : (r 0x0E = 6 ∨ r 0x0E = 0xB) ∧ r 0x756 = 0) : Before F n r' ∧ Truck k.watch A.listEnd b s l r' := by
  obtain ⟨x, y, h1, ⟨h2, h3⟩, h4⟩ := Trip.must t
  have sm := shrunk_trans (shrunk dead_small h1) (shrunk_trans (.inl (h3 _ (by decide))) (shrunk dead_small h4.2))
  have go {u v : Ram} (s : dead.Still u v) (h : u 0x0E = 6 ∨ u 0x0E = 0xB) : v 0x0E = 6 ∨ v 0x0E = 0xB := by
    rcases s.2 (0x0E, .set [6, 0xB]) List.mem_cons_self with e | e
    · rw [e]; exact h
    · simpa [VS.mem] using e
  have e := go h4.2 (by rw [h3 _ (by decide)]; exact go h1 h.1)
  exact ⟨e.imp .inl fun e => .inl ⟨e, sm.elim (fun e => e.trans h.2) id⟩, ((T.congr fun a ha => h1.1 a (List.mem_append_left _ ha)).loaded hb h2).congr fun a ha => h4.2.1 a (List.mem_append_left _ ha)⟩

/-! ## The heads -/

/-- A head whose gate is not passed: the game is paused, and nothing happens. -/
theorem gate_end {m m' : Follow} {R : Ram → Ram → Prop} {es : List (Kind × (Ram → Ram → Prop) × Follow)}
    (t : Trip true false m ((.must, fun r r' => r' = r, m) :: (.gate, R, m') :: es) r r') (h : ∀ s ∈ es, s.1 ≠ .gate) : m.Still r r' := by
  obtain ⟨a, b, h1, h2, t⟩ := t.must
  subst h2
  rcases t.gate with t | ⟨_, _, _, _, t⟩
  · exact h1.trans t
  · exact (t.not_whole h).elim

theorem waiting_same {x : Ram} (h : waiting.Still r x) : ∀ a ∈ allCells, x a = r a := h.1

theorem waiting_quiet {x : Ram} (h : waiting.Still r x) : Quiet [0x70B, 0x70D, 0x756, 0x57] r x :=
  ⟨waiting_drift h, fun a ha => h.1 a (by revert a; decide), fun a ha => h.1 a (by revert a; decide)⟩

/-- What the timers do. -/
theorem tocked_quiet {x : Ram} (h : Tocked r x) : Drift r x ∧ (∀ a ∈ loading.held, x a = r a) ∧ ∀ a ∈ [0x0E, 0x70B, 0x70D, 0x756, 0x57, 0x74E], x a = r a := by
  have o {a : UInt16} (g : a ≠ 0x747 ∧ a ≠ 0x09) : x a = r a := h.2.2.2 a g.1 g.2
  exact ⟨.of_same fun a ha => o (by revert a; decide), fun a ha => o (by revert a; decide), fun a ha => o (by revert a; decide)⟩

theorem counted_quiet {x : Ram} (h : Counted r x) : Drift r x ∧ (∀ a ∈ loading.held, x a = r a) ∧ ∀ a ∈ [0x0E, 0x747, 0x70B, 0x70D, 0x756, 0x57, 0x74E], x a = r a := by
  have o {a : UInt16} (g : a ≠ 0x09) : x a = r a := h.2 a g
  exact ⟨.of_same fun a ha => o (by revert a; decide), fun a ha => o (by revert a; decide), fun a ha => o (by revert a; decide)⟩

/-- A head in which he is frozen: only the timers. -/
theorem frozen_head {m : Follow} (t : Trip false true waiting (effs2 (k.frozen m)) r r') :
    ∃ y, Drift r y ∧ (∀ a ∈ loading.held, y a = r a) ∧ (∀ a ∈ [0x0E, 0x70B, 0x70D, 0x756], y a = r a) ∧ (y 0x747).toNat + 1 = (r 0x747).toNat ∧
      y 9 = r 9 + 1 ∧ m.Still y r' := by
  obtain ⟨a, b, h1, h2, t⟩ := Trip.must t
  have h2 : b = a := h2
  subst h2
  obtain ⟨c, d, h3, h4, t⟩ := t.goes
  have q := waiting_quiet (h1.trans h3)
  obtain ⟨d1, l1, e1⟩ := tocked_quiet h4
  refine ⟨d, q.drift.trans d1, fun a ha => (l1 a ha).trans (q.load a ha), fun a ha => ?_, ?_, ?_, t.2⟩
  · exact (e1 a (by revert a; decide)).trans (q.keep a (by revert a; decide))
  · rw [ticked h4, q.keep 0x747 (by decide)]
  · rw [h4.2.2.1, q.keep 9 (by decide)]

theorem Stopped.wait (h : Stopped Size n r) (u : (r' 0x747).toNat + 1 = (r 0x747).toNat) (c : r' 9 = r 9 + 1)
    (e : ∀ a ∈ [0x0E, 0x70B, 0x70D], r' a = r a) (d : Drift r r') (u9 : r 0x0E = 9 → 0xC6 ≤ (r 0x747).toNat)
    (uC : r 0x0E = 0xC → 0xC2 ≤ (r 0x747).toNat) (uA : r 0x0E = 0xA → 0xF1 ≤ (r 0x747).toNat) : Stopped SizeMid (n + 1) r' := by
  have g {t : Nat} (z : Size t r) : SizeMid t r' := z.tick u c (e _ (by decide)) (e _ (by decide))
  have lt := (r 0x747).toNat_lt
  unfold Stopped
  rw [e 0x0E (by decide), e 0x70B (by decide)]
  rcases h with ⟨a, b, p, s⟩ | ⟨a, b, p, s⟩ | ⟨a, b, p, s⟩
  · have := u9 a
    have p := p.drift d
    unfold Pot at p
    exact .inl ⟨a, by omega, by unfold Pot; omega, g s⟩
  · have := uC a
    have p := p.drift d
    unfold Pot at p
    exact .inr (.inl ⟨a, by omega, by unfold Pot; omega, s⟩)
  · have := uA a
    have p := p.drift d
    unfold Pot at p
    have c := hurt_still (u := (r' 0x747).toNat) (by omega) (by omega)
    rw [u] at c
    exact .inr (.inr ⟨a, by omega, by unfold Pot; omega, g s⟩)

theorem Kit.wait_head (t : Trip false true waiting (effs2 (k.frozen waiting)) r r') (T : Truck k.watch A.listEnd b s l r) (g : Hale r)
    (h : Stopped Size n r) (u9 : r 0x0E = 9 → 0xC6 ≤ (r 0x747).toNat)
    (uC : r 0x0E = 0xC → 0xC2 ≤ (r 0x747).toNat) (uA : r 0x0E = 0xA → 0xF1 ≤ (r 0x747).toNat) :
    Truck k.watch A.listEnd b s l r' ∧ Halfway (n + 1) r' := by
  obtain ⟨y, d, ld, e, u, c, st⟩ := frozen_head t
  have q := waiting_quiet st
  have d' := d.trans q.drift
  refine ⟨(T.congr ld).congr q.load, .inr ⟨d'.hale g, h.wait ?_ ?_ (fun a ha => ?_) d' u9 uC uA⟩⟩
  · rw [q.keep 0x747 (by decide)]; exact u
  · rw [q.keep 9 (by decide)]; exact c
  · exact (q.keep a (by revert a; decide)).trans (e a (by revert a; decide))

/-- The frame in which the change of size may begin. -/
theorem Kit.first_head (t : Trip false true waiting (effs2 (k.frozen swelling)) r r') (T : Truck k.watch A.listEnd b s l r) (g : Hale r)
    (h : Stopped Size n r) (z : r 0x70B = 0) (ten : (r 0x70D).toNat ≤ 9)
    (hu : r 0x0E = 9 ∧ (r 0x747).toNat = 0xF9 ∨ r 0x0E = 0xA ∧ (r 0x747).toNat = 0xF1) :
    Truck k.watch A.listEnd b s l r' ∧ Halfway (n + 1) r' := by
  obtain ⟨y, d, ld, e, u, c, st⟩ := frozen_head t
  have o {a : UInt16} (ha : a ∈ swelling.held) : r' a = y a := st.1 a ha
  have d' := d.trans (swelling_drift st)
  have eE : r' 0x0E = r 0x0E := (o (by decide)).trans (e _ (by decide))
  have eu : r' 0x747 = y 0x747 := o (by decide)
  have eB := st.2 (0x70B, .set [1]) (by simp [swelling])
  have eD := st.2 (0x70D, .set [0]) (by simp [swelling])
  simp only [VS.mem, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at eB eD
  rw [e _ (by decide)] at eB eD
  have sz {t : Nat} (ht : (r' 0x747).toNat = t) : SizeMid t r' := by
    rcases eB with eB | eB
    · exact .inl (eB.trans z)
    · refine .inr ⟨eB, by omega, ?_, ?_⟩
      · split
        · omega
        · rename_i h0
          have : (r' 9 &&& 3).toNat ≠ 0 := fun h => h0 (UInt8.toNat_inj.1 h)
          have e9 : r' 0x09 = r' 9 := rfl
          omega
      · rcases eD with eD | eD <;> rw [eD]
        · exact ten
        · decide
  refine ⟨(T.congr ld).congr fun a ha => o (by revert a; decide), .inr ⟨d'.hale g, ?_⟩⟩
  unfold Stopped
  rw [eE]
  rcases hu with ⟨h9, hu⟩ | ⟨hA, hu⟩
  · rcases h with ⟨a, _, p, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
    · have p := p.drift d'
      unfold Pot at p
      exact .inl ⟨a, by rw [eu]; omega, by unfold Pot; rw [eu]; omega, sz (by rw [eu]; omega)⟩
    · rw [a] at h9; cases h9
    · rw [a] at h9; cases h9
  · rcases h with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _, p, _⟩
    · rw [a] at hA; cases hA
    · rw [a] at hA; cases hA
    · have p := p.drift d'
      unfold Pot at p
      have c := hurt_still (u := (y 0x747).toNat) (by omega) (by omega)
      rw [u] at c
      exact .inr (.inr ⟨a, by rw [eu]; omega, by unfold Pot; rw [eu]; omega, sz (by rw [eu]; omega)⟩)

/-- The last frame of an interruption: he gets back into normal control. -/
theorem Kit.last_head (t : Trip false true waiting (effs2 (k.frozen waking)) r r') (T : Truck k.watch A.listEnd b s l r) (g : Hale r)
    (h : Stopped Size n r) (z : r 0x70B = 0) (z7 : r' 0x747 = 0) (hu : r 0x0E ≠ 0xA → (r 0x747).toNat ≤ 0xC5) : Truck k.watch A.listEnd b s l r' ∧ Hale r' ∧ Back (n + 1) r' := by
  obtain ⟨y, d, ld, e, u, c, st⟩ := frozen_head t
  have o {a : UInt16} (ha : a ∈ waking.held) : r' a = y a := st.1 a ha
  have d' := d.trans (waking_drift st)
  have lt := (r 0x747).toNat_lt
  refine ⟨(T.congr ld).congr fun a ha => o (by revert a; decide), d'.hale g, ?_, z7, (o (by decide)).trans ((e _ (by decide)).trans z)⟩
  rcases h with ⟨a, b, p, _⟩ | ⟨a, b, p, _⟩ | ⟨_, b, p, _⟩
  · have p := p.drift d'
    have := hu (by rw [a]; decide)
    unfold Pot at p ⊢; omega
  · have p := p.drift d'
    have := hu (by rw [a]; decide)
    unfold Pot at p ⊢; omega
  · have p := p.drift d'
    have := hurt_least b (by omega)
    unfold Pot at p ⊢; omega

/-! ### The heads in which his routine runs -/

/-- Behind his routine, up to the push. -/
structure Near (ex : List UInt16) (d y : Ram) : Prop where
  col : colliding.Still d y
  same : ∀ a ∈ [0x6FF, 0x747, 9, 0x70B, 0x70D] ++ ex, y a = d a
  engine : y 0x0E = d 0x0E ∨ Down y

theorem moving_near {x y : Ram} (h : (moving ex).Still x y) : Near ex x y := by
  refine ⟨moving_colliding h, fun a ha => h.1 a ?_, (h.2 (0x0E, .set [6]) (by simp [moving])).imp id fun k => .inl (by simpa [VS.mem] using k)⟩
  rcases List.mem_append.1 ha with ha | ha
  · have : ∀ a ∈ ([0x6FF, 0x747, 9, 0x70B, 0x70D] : List UInt16), a ∈ (moving []).held := by decide
    exact List.mem_append_left _ (by simpa [moving] using this a ha)
  · exact List.mem_append_right _ ha

theorem footed_near (hex : ∀ a ∈ ex, a = 0x756) {x y : Ram} (h : Footed x y) : Near ex x y := by
  refine ⟨footed_colliding h, fun a ha => h a ?_, .inl (h _ (by decide))⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact (by decide : ∀ a ∈ ([0x6FF, 0x747, 9, 0x70B, 0x70D] : List UInt16), a ∉ Probe.used) a ha
  · rw [hex a ha]; decide

theorem sunk_near (hex : ∀ a ∈ ex, a = 0x756) {x y : Ram} (h : Sunk x y) : Near ex x y := by
  refine ⟨sunk_colliding h, fun a ha => ?_, .inr (.inr h.1)⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact h.2.2 a ((by decide : ∀ a ∈ ([0x6FF, 0x747, 9, 0x70B, 0x70D] : List UInt16), a ≠ 0x0E) a ha)
      ((by decide : ∀ a ∈ ([0x6FF, 0x747, 9, 0x70B, 0x70D] : List UInt16), a ≠ 0x6DE) a ha)
  · rw [hex a ha]; exact h.2.2 _ (by decide) (by decide)

theorem Near.trans {x y z : Ram} (h : Near ex x y) (h' : Near ex y z) : Near ex x z :=
  ⟨h.col.trans h'.col, fun a ha => (h'.same a ha).trans (h.same a ha), by
    rcases h'.engine with e | e
    · rw [e]; exact h.engine.imp id fun k => k.congr e
    · exact .inr e⟩

theorem runs_head {t j : Joint A} (hex : ∀ a ∈ ex, a = 0x756) (tr : Trip false true waiting (effs2 (k.runs t j ex)) r r') :
    ∃ a b c d y z, waiting.Still r a ∧ t.eff a b ∧ waiting.Still b c ∧ j.eff c d ∧ Near ex d y ∧ (z = y ∨ Push.Pushed y z) ∧
      (moving ex).Still z r' := by
  obtain ⟨a0, a, h1, h2, tr⟩ := Trip.must tr
  have h2 : a = a0 := h2
  subst h2
  obtain ⟨a1, b, h3, h4, tr⟩ := tr.goes
  obtain ⟨c, d, h5, h6, tr⟩ := tr.each
  have last1 {x : Ram} (q : Near ex d x) (tr : Trip false true (moving ex) [(.opt, Push.Pushed, pushed ex)] x r') :
      ∃ y z, Near ex d y ∧ (z = y ∨ Push.Pushed y z) ∧ (moving ex).Still z r' := by
    rcases tr.opt with tr | ⟨y, z, g1, g2, tr⟩
    · exact ⟨x, x, q, .inl rfl, tr.2⟩
    · exact ⟨y, z, q.trans (moving_near g1), .inr g2, tr.2⟩
  have last {x : Ram} (q : Near ex d x) (tr : Trip false true (moving ex) [(.opt, k.sink.eff, moving ex), (.opt, Push.Pushed, pushed ex)] x r') :
      ∃ y z, Near ex d y ∧ (z = y ∨ Push.Pushed y z) ∧ (moving ex).Still z r' := by
    rcases tr.opt with tr | ⟨y, z, g1, g2, tr⟩
    · exact last1 q tr
    · exact last1 ((q.trans (moving_near g1)).trans (sunk_near hex (k.sink_eff _ _ g2))) tr
  rcases Trip.opt tr with tr | ⟨x, y, g1, g2, tr⟩
  · obtain ⟨y, z, h⟩ := last (moving_near (.refl _ _)) tr
    exact ⟨a1, b, c, d, y, z, h1.trans h3, h4, h5, h6, h⟩
  · obtain ⟨y, z, h⟩ := last ((moving_near g1).trans (footed_near hex (k.aim_eff _ _ g2))) tr
    exact ⟨a1, b, c, d, y, z, h1.trans h3, h4, h5, h6, h⟩

/-- What is left of the state behind his routine at the enemies. -/
theorem runs_end (hex : ∀ a ∈ ex, a = 0x756) {d y z : Ram} (h : Near ex d y) (p : z = y ∨ Push.Pushed y z) (h' : (moving ex).Still z r') :
    Drift z r' ∧ (∀ a ∈ loading.held, r' a = d a) ∧ (∀ a ∈ [0x747, 9, 0x70B, 0x70D] ++ ex, r' a = d a) ∧ (r' 0x0E = d 0x0E ∨ Down r') := by
  have o {a : UInt16} (ha : a ∉ Push.pushed) : z a = y a := by
    rcases p with rfl | p
    · rfl
    · exact p.1 a ha
  have q := moving_near h'
  refine ⟨moving_drift h', fun a ha => ?_, fun a ha => ?_, ?_⟩
  · rw [moving_load h' a ha, o (by revert a; decide)]
    exact h.col.1 a (by revert a; decide)
  · have ha' : a ∈ [0x6FF, 0x747, 9, 0x70B, 0x70D] ++ ex := by
      rcases List.mem_append.1 ha with ha | ha
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ ha)
      · exact List.mem_append_right _ ha
    rw [q.same a ha', o ?_, h.same a ha']
    rcases List.mem_append.1 ha with ha | ha
    · exact (by decide : ∀ a ∈ ([0x747, 9, 0x70B, 0x70D] : List UInt16), a ∉ Push.pushed) a ha
    · rw [hex a ha]; decide
  · rcases q.engine with e | e
    · rw [e, o (by decide)]; exact h.engine.imp id fun k => k.congr (e.trans (o (by decide)))
    · exact .inr e

/-- Up to his routine. -/
structure Ready (r c : Ram) : Prop where
  drift : Drift r c
  load : ∀ a ∈ loading.held, c a = r a
  keep : ∀ a ∈ [0x0E, 0x70B, 0x70D, 0x756, 0x57, 0x74E], c a = r a

theorem Ready.of_quiet {x y : Ram} (q : waiting.Still x y) : Ready x y :=
  ⟨waiting_drift q, (waiting_quiet q).load, fun a ha => q.1 a (by revert a; decide)⟩
theorem Ready.trans {x y z : Ram} (h : Ready x y) (h' : Ready y z) : Ready x z :=
  ⟨h.drift.trans h'.drift, fun a ha => (h'.load a ha).trans (h.load a ha), fun a ha => (h'.keep a ha).trans (h.keep a ha)⟩

theorem ready_tick {x y z w : Ram} (h : waiting.Still x y) (t : Tocked y z) (h' : waiting.Still z w) :
    Ready x w ∧ (w 0x747).toNat + 1 = (x 0x747).toNat ∧ w 9 = x 9 + 1 := by
  obtain ⟨d, l, e⟩ := tocked_quiet t
  refine ⟨((Ready.of_quiet h).trans ⟨d, l, e⟩).trans (.of_quiet h'), ?_, ?_⟩
  · rw [h'.1 0x747 (by decide), ticked t, h.1 0x747 (by decide)]
  · rw [h'.1 9 (by decide), t.2.2.1]; exact congrArg (· + 1) (h.1 9 (by decide))

theorem ready_inc {x y z w : Ram} (h : waiting.Still x y) (t : Counted y z) (h' : waiting.Still z w) : Ready x w ∧ w 0x747 = x 0x747 := by
  obtain ⟨d, l, e⟩ := counted_quiet t
  refine ⟨((Ready.of_quiet h).trans ⟨d, l, fun a ha => e a (by revert a; decide)⟩).trans (.of_quiet h'), ?_⟩
  rw [h'.1 0x747 (by decide), e _ (by decide), h.1 0x747 (by decide)]

theorem outside {i : UInt16} (h : i ∈ [0x0E, 0x747, 9, 0x70B, 0x70D, 0x756]) : i < 0x800 ∧ inRanges moveRanges i = false := by revert i; decide

/-- His routine and the push, for every frame in which he can move. -/
theorem moved_numbers {c d y z : Ram} (g : Hale c) (z0 : c 0x70B = 0) (n0 : c 0x0E ≠ 0x0B) (T : Truck w A.listEnd b s l c) (hl : l + 3 < 0xFF00)
    (st : Stepped c d) (h : Near ex d y) (p : z = y ∨ Push.Pushed y z) :
    Hale z ∧ pace z ≤ pace c + 640 ∧ Truck w A.listEnd (b + 3) s (l + 3) d := by
  have S : Steer c := ⟨z0, g.firm.edge, g.firm.shown, g.firm.speed, g.firm.falls⟩
  obtain ⟨h1, h2, _⟩ := body_moved n0 S (T.world (by omega)) st h.col (h.same _ (by simp)) p
  have := allowL_le (speed_ok S.speed)
  exact ⟨h1, by omega, T.stepped S st (by omega)⟩

/-- The same while his size changes. -/
theorem sized_numbers {c d y z : Ram} (g : Hale c) (T : Truck w A.listEnd b s l c) (hl : l + 3 < 0xFF00)
    (st : Sizing c d) (h : Near ex d y) (p : z = y ∨ Push.Pushed y z) :
    Hale z ∧ pace z ≤ pace c + 768 ∧ Truck w A.listEnd (b + 3) s (l + 3) d := by
  obtain ⟨h1, h2⟩ := body_sized g st (T.world (by omega)) h.col (h.same _ (by simp)) p
  exact ⟨h1, h2, T.sized g (st.agree g.firm.falls.state) st.same (by omega)⟩

/-- Later frames of an injury: he moves by at most 768, and the timer goes down. -/
theorem hurt_numbers {d z : Ram} (h : Stopped Size n r) (hA : r 0x0E = 0xA) (hu : 0xCA ≤ (r 0x747).toNat ∧ (r 0x747).toNat ≤ 0xF0)
    {c : Ram} (y : Ready r c) (u : (c 0x747).toNat + 1 = (r 0x747).toNat) (c9 : c 9 = r 9 + 1)
    (ed : ∀ a ∈ [0x0E, 0x747, 9, 0x70B, 0x70D, 0x756], d a = c a) (g : Hale z) (pz : pace z ≤ pace c + 768) (dr : Drift z r')
    (es : ∀ a ∈ [0x747, 9, 0x70B, 0x70D], r' a = d a) (eE : r' 0x0E = d 0x0E ∨ Down r') : Halfway (n + 1) r' := by
  rcases eE with eE | eE
  · have e {a : UInt16} (h1 : a ∈ [0x747, 9, 0x70B, 0x70D]) : r' a = c a := (es a h1).trans (ed a (by revert a; decide))
    have u' : (r' 0x747).toNat + 1 = (r 0x747).toNat := by rw [e (by decide)]; exact u
    have z0 : Stopped Size n r := h
    rcases h with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, _, p, s⟩
    · rw [a] at hA; cases hA
    · rw [a] at hA; cases hA
    · refine .inr ⟨dr.hale g, .inr (.inr ⟨?_, by omega, ?_, ?_⟩)⟩
      · rw [eE, ed _ (by decide), y.keep _ (by decide)]; exact hA
      · have k := hurt_moves (u := (r' 0x747).toNat) (by omega) (by omega)
        rw [u'] at k
        have e1 := dr.pace
        have e2 := y.drift.pace
        unfold Pot at p ⊢; omega
      · exact s.tick u' ((e (by decide)).trans c9) ((e (by decide)).trans (y.keep _ (by decide))) ((e (by decide)).trans (y.keep _ (by decide)))
  · exact .inl eE

theorem Kit.shrink_head (t : Trip false true waiting (effs2 (k.runs k.tickJ k.sizeJ [])) r r') (T : Truck k.watch A.listEnd b s l r) (hl : l + 3 < 0xFF00)
    (g : Hale r) (h : Stopped Size n r) (hA : r 0x0E = 0xA) (hu : 0xCA ≤ (r 0x747).toNat ∧ (r 0x747).toNat ≤ 0xF0) :
    Truck k.watch A.listEnd (b + 3) s (l + 3) r' ∧ Halfway (n + 1) r' := by
  obtain ⟨a, b', c, d, y, z, h1, h2, h3, h4, h5, h6, h7⟩ := runs_head (by simp) t
  obtain ⟨rd, u, c9⟩ := ready_tick h1 h2 h3
  obtain ⟨g', p', T'⟩ := sized_numbers (rd.drift.hale g) (T.congr rd.load) hl h4 h5 h6
  obtain ⟨dr, ld, es, eE⟩ := runs_end (by simp) h5 h6 h7
  exact ⟨T'.congr ld, hurt_numbers h hA hu rd u c9 (fun a ha => h4.same a (outside ha).1 (outside ha).2) g' p' dr es eE⟩

theorem Kit.hurt_head (t : Trip false true waiting (effs2 (k.runs k.tickJ k.moveJ [])) r r') (T : Truck k.watch A.listEnd b s l r) (hl : l + 3 < 0xFF00)
    (g : Hale r) (h : Stopped Size n r) (z0 : r 0x70B = 0) (hA : r 0x0E = 0xA) (hu : 0xCA ≤ (r 0x747).toNat ∧ (r 0x747).toNat ≤ 0xF0) :
    Truck k.watch A.listEnd (b + 3) s (l + 3) r' ∧ Halfway (n + 1) r' := by
  obtain ⟨a, b', c, d, y, z, h1, h2, h3, h4, h5, h6, h7⟩ := runs_head (by simp) t
  obtain ⟨rd, u, c9⟩ := ready_tick h1 h2 h3
  obtain ⟨g', p', T'⟩ := moved_numbers (rd.drift.hale g) ((rd.keep _ (by decide)).trans z0) (by rw [rd.keep _ (by decide), hA]; decide)
    (T.congr rd.load) hl h4 h5 h6
  obtain ⟨dr, ld, es, eE⟩ := runs_end (by simp) h5 h6 h7
  exact ⟨T'.congr ld, hurt_numbers h hA hu rd u c9 (fun a ha => h4.same a (outside ha).1 (outside ha).2) g' (by omega) dr es eE⟩

theorem Kit.back_head (t : Trip false true waiting (effs2 (k.runs k.incJ k.moveJ [])) r r') (T : Truck k.watch A.listEnd b s l r) (hl : l + 3 < 0xFF00)
    (g : Hale r) (h : Back n r) (h8 : r 0x0E = 8) : Truck k.watch A.listEnd (b + 3) s (l + 3) r' ∧ Hale r' ∧ Back (n + 1) r' := by
  obtain ⟨a, b', c, d, y, z, h1, h2, h3, h4, h5, h6, h7⟩ := runs_head (by simp) t
  obtain ⟨rd, u⟩ := ready_inc h1 h2 h3
  obtain ⟨g', p', T'⟩ := moved_numbers (rd.drift.hale g) ((rd.keep _ (by decide)).trans h.size) (by rw [rd.keep _ (by decide), h8]; decide)
    (T.congr rd.load) hl h4 h5 h6
  obtain ⟨dr, ld, es, _⟩ := runs_end (by simp) h5 h6 h7
  have ed {a : UInt16} (ha : a ∈ [0x0E, 0x747, 9, 0x70B, 0x70D, 0x756]) : d a = c a := h4.same a (outside ha).1 (outside ha).2
  refine ⟨T'.congr ld, dr.hale g', ?_, ?_, ?_⟩
  · have p := h.pot
    have e1 := dr.pace
    have e2 := rd.drift.pace
    unfold Pot at p ⊢; omega
  · rw [es _ (by decide), ed (by decide), u]; exact h.timer
  · rw [es _ (by decide), ed (by decide), rd.keep _ (by decide)]; exact h.size

theorem Kit.open_head {N : Nat} (R : Runner k.lane N F) (hn : n < N) (t : Trip false true waiting (effs2 (k.runs k.incJ k.moveJ [0x756])) r r')
    (T : Truck k.watch A.listEnd b s l r) (hl : l + 3 < 0xFF00)
    (g : Hale r) (h : Open F n r) (h8 : r 0x0E = 8) (dk : r 0x74E ≠ 0) :
    Truck k.watch A.listEnd (b + 3) s (l + 3) r' ∧ Hale r' ∧ Open F (n + 1) r' := by
  obtain ⟨a, b', c, d, y, z, h1, h2, h3, h4, h5, h6, h7⟩ := runs_head (by simp) t
  obtain ⟨rd, u⟩ := ready_inc h1 h2 h3
  have gc := rd.drift.hale g
  have zc : c 0x70B = 0 := (rd.keep _ (by decide)).trans h.size
  have c8 : c 0x0E = 8 := (rd.keep _ (by decide)).trans h8
  have Tc := T.congr rd.load
  obtain ⟨g', _, T'⟩ := moved_numbers gc zc (by rw [c8]; decide) Tc hl h4 h5 h6
  obtain ⟨dr, ld, es, _⟩ := runs_end (by simp) h5 h6 h7
  have ed {a : UInt16} (ha : a ∈ [0x0E, 0x747, 9, 0x70B, 0x70D, 0x756]) : d a = c a := h4.same a (outside ha).1 (outside ha).2
  refine ⟨T'.congr ld, dr.hale g', fun v hv => ?_, ?_, ?_, ?_⟩
  · have S : Steer c := ⟨zc, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
    have P := paced_moved c8 (by rw [rd.keep _ (by decide)]; exact dk) S (Tc.world (by omega)) h4 h5.col (h5.same _ (by simp)) h6 (v := v) (by
      rcases hv with rfl | rfl
      · exact dr.speed
      · exact .inr rfl)
    have ex : readX c = { readX r with v := r 0x57 } := by rw [rd.drift.speeds, rd.keep _ (by decide)]
    rw [ex, rd.drift.pace] at P
    have := R.move hn (h.run _ (.inl rfl)) P
    rw [dr.speeds, dr.pace]; exact this
  · rw [es _ (by decide), ed (by decide), u]; exact h.timer
  · rw [es _ (by decide), ed (by decide), rd.keep _ (by decide)]; exact h.size
  · rw [es _ (by decide), ed (by decide), rd.keep _ (by decide)]; exact h.star

theorem Kit.dies_head (t : Trip false true dying (effs2 k.dies) r r') (T : Truck k.watch A.listEnd b s l r) (hl : l + 3 < 0xFF00) :
    Truck k.watch A.listEnd (b + 3) s (l + 3) r' := by
  obtain ⟨a0, a, h1, h2, t⟩ := Trip.must t
  have h2 : a = a0 := h2
  subst h2
  obtain ⟨c0, c, h3, h4, t⟩ := t.goes
  have h4 : c = c0 := h4
  subst h4
  have l1 : ∀ a ∈ loading.held, c a = r a := fun i hi => ((h1.trans h3).1 i (List.mem_append_left _ hi))
  have T1 := T.congr l1
  rcases Trip.opt t with t | ⟨x, y, g1, g2, t⟩
  · exact (T1.congr fun a ha => t.2.1 a (List.mem_append_left _ ha)).mono (by omega) (Nat.le_refl _) (by omega)
  · exact ((T1.congr fun a ha => g1.1 a (List.mem_append_left _ ha)).scrolled g2 (by omega)).congr fun a ha => t.2.1 a (List.mem_append_left _ ha)

/-! ## What the cuts need -/

/-- The tails need the loader within `top`. -/
theorem tail_needs {m : Follow} {js : List (Station A)} (hb : w → b ≤ top) (hr : w → top < 16 * A.lastCol)
    (hs : ∀ m' ∈ m :: js.map (·.2.2), ∀ a ∈ loading.held, a ∈ m'.held)
    (he : ∀ j ∈ js, (∀ x y, j.2.1.eff x y → Loaded A.listEnd A.lastCol x y) ∧ ∀ x, (w → Behind A.listEnd top x) → j.2.1.need x)
    (T : Truck w A.listEnd b s l r) : Needs2 m js r :=
  Needs2.inv (fun x => w → Behind A.listEnd top x) (fun m' hm x y h p i => (p i).congr fun a ha => h.1 a (hs m' hm a ha))
    (fun j hj x y h p i => (p i).loaded (hr i) ((he j hj).1 x y h)) (fun j hj x p => (he j hj).2 x p) (fun i => (T.load i).mono (hb i))

theorem foes_holds (lo : Cells) : ∀ a ∈ loading.held, a ∈ (foes ex lo).held := fun a ha => by
  simp only [foes, List.mem_append]; exact .inl (.inl (.inl ha))

theorem struck_loads {vs : List UInt8} {x y : Ram} (h : Struck vs x y) : Loaded A.listEnd A.lastCol x y := .inl (struck h).2.1

theorem Kit.need_still (hb : k.watch → b ≤ top) (T : Truck k.watch A.listEnd b s l r) : Needs2 (foes [0x70B] small) k.tailStill r :=
  tail_needs hb k.room (fun m' hm => by
      simp only [Area.Kit.tailStill, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
      subst hm; exact foes_holds _) (fun j hj => by
      simp only [Area.Kit.tailStill, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => h.1, k.stage⟩) T

theorem Kit.need_size (hb : k.watch → b ≤ top) (T : Truck k.watch A.listEnd b s l r) : Needs2 (foes [0x70B, 0x70D] small) k.tailSize r :=
  tail_needs hb k.room (fun m' hm => by
      simp only [Area.Kit.tailSize, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
      subst hm; exact foes_holds _) (fun j hj => by
      simp only [Area.Kit.tailSize, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => h.1, k.stage⟩) T

theorem Kit.need_anim (hb : k.watch → b ≤ top) (T : Truck k.watch A.listEnd b s l r) : Needs2 (foes [0x70B, 0x70D] small) k.tailAnim r :=
  tail_needs hb k.room (fun m' hm => by
      simp only [Area.Kit.tailAnim, Area.Kit.tailSize, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
      subst hm; exact foes_holds _) (fun j hj => by
      simp only [Area.Kit.tailAnim, Area.Kit.tailSize, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact ⟨fun x y (h : Grown x y) => .inl fun a ha => h.2.2.2 a (by revert a; decide) (by revert a; decide), fun _ _ => trivial⟩
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => h.1, k.stage⟩) T

theorem Kit.need_back (hb : k.watch → b ≤ top) (T : Truck k.watch A.listEnd b s l r) : Needs2 (foes [0x70B] []) k.tailBack r :=
  tail_needs hb k.room (fun m' hm => by
      simp only [Area.Kit.tailBack, Area.Kit.tailStill, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
      rcases hm with rfl | rfl <;> exact foes_holds _) (fun j hj => by
      simp only [Area.Kit.tailBack, Area.Kit.tailStill, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => h.1, k.stage⟩) T

theorem Kit.need_open (hb : k.watch → b ≤ top) (T : Truck k.watch A.listEnd b s l r) : Needs2 openMode k.tailOpen r :=
  tail_needs hb k.room (fun m' hm => by
      simp only [Area.Kit.tailOpen, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact foes_holds _) (fun j hj => by
      simp only [Area.Kit.tailOpen, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun _ _ => struck_loads, fun _ _ => trivial⟩
      · exact ⟨fun x y h => .inl fun a _ => by rw [h.1], fun _ _ => trivial⟩
      · exact ⟨fun _ _ h => h.1, k.stage⟩) T

theorem Kit.need_dies (hb : k.watch → b ≤ top) (T : Truck k.watch A.listEnd b s l r) : Needs2 dead k.tailDies r :=
  tail_needs hb k.room (fun m' hm => by
      simp only [Area.Kit.tailDies, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
      subst hm; exact fun _ ha => List.mem_append_left _ ha) (fun j hj => by
      simp only [Area.Kit.tailDies, List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj
      exact ⟨fun _ _ h => h.1, k.stage⟩) T

theorem Needs2.cons {m : Follow} {j : Station A} {js : List (Station A)} (h1 : j.1 = .opt → Needs2 m js r)
    (h2 : ∀ a, m.Still r a → j.2.1.need a ∧ ∀ b, j.2.1.eff a b → Needs2 j.2.2 js b) : Needs2 m (j :: js) r := ⟨h1, h2⟩

/-- A head in which his routine runs needs what is said of his place behind it. -/
theorem runs_needs {t j : Joint A} (ht : ∀ x, t.need x) (hex : ∀ a ∈ ex, a = 0x756)
    (W : ∀ a b c, waiting.Still r a → t.eff a b → waiting.Still b c → j.need c ∧ ∀ d y, j.eff c d → Near ex d y → k.aim.need y) :
    Needs2 waiting (k.runs t j ex) r := by
  have push1 {x : Ram} : Needs2 (moving ex) [(.opt, pushJoint A k.lim k.push, pushed ex)] x :=
    .cons (fun _ => trivial) fun _ _ => ⟨trivial, fun _ _ => trivial⟩
  have push {x : Ram} : Needs2 (moving ex) [(.opt, k.sink, moving ex), (.opt, pushJoint A k.lim k.push, pushed ex)] x :=
    .cons (fun _ => push1) fun _ _ => ⟨k.sink_free _, fun _ _ => push1⟩
  refine Needs2.cons (fun h => nomatch h) fun a0 h1 => ⟨trivial, fun a h2 => ?_⟩
  have h2 : a = a0 := h2
  subst h2
  refine Needs2.cons (fun h => nomatch h) fun a1 h3 => ⟨ht _, fun b h4 => ?_⟩
  refine Needs2.cons (fun h => nomatch h) fun c h5 => ?_
  obtain ⟨n1, n2⟩ := W a1 b c (h1.trans h3) h4 h5
  refine ⟨n1, fun d h6 => ?_⟩
  exact Needs2.cons (fun _ => push) fun y h7 => ⟨n2 d y h6 (moving_near h7), fun _ _ => push⟩

/-- Where he is behind his routine. -/
theorem Kit.placed {d y : Ram} (h : Near ex d y) (g : Hale y) (p : pace y < k.lane * 256) (T : Truck k.watch A.listEnd b s0 l d) (hl : l < 0xFF00) :
    k.aim.need y ∧ ∃ l ∈ k.alts, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  have Ty := T.congr fun a ha => h.col.1 a (by revert a; decide)
  have hi := Ty.high
  have pl := place_of_pace g.firm.shown (Ty.world hl) (n := k.lane) (by omega) (by have := k.lane_ok; omega)
  exact ⟨k.aimed y Ty.low (by omega) pl g.firm.shown, k.spots y Ty.low (by omega) pl g.firm.shown⟩

/-- The needs of his routine and of the cut behind it. -/
theorem Kit.needs_of {j : Joint A} {c : Ram} (hj : ∀ x, j.need x)
    (W : ∀ d y, j.eff c d → Near ex d y → Hale y ∧ pace y < k.lane * 256 ∧ Truck k.watch A.listEnd b s0 l d) (hl : l < 0xFF00) :
    (altJoint j k.alts).need c ∧ ∀ d y, (altJoint j k.alts).eff c d → Near ex d y → k.aim.need y := by
  refine ⟨⟨hj c, fun d _ h => ?_⟩, fun d y h q => ?_⟩
  · obtain ⟨g, p, T⟩ := W d d h (moving_near (.refl _ _))
    exact (Kit.placed (moving_near (ex := ex) (.refl _ _)) g p T hl).2
  · obtain ⟨g, p, T⟩ := W d y h q
    exact (Kit.placed q g p T hl).1

theorem Kit.need_tock {N : Nat} (hN : 40 * 256 + 640 * N + 1024 ≤ 37120 + k.lane * 256) (hn : n < N) (T : Truck k.watch A.listEnd b s0 l r) (hl : l + 3 < 0xFF00) (g : Hale r) (h : Stopped Size n r) (hA : r 0x0E = 0xA) :
    Needs2 waiting (k.runs k.tickJ k.sizeJ []) r ∧ (r 0x70B = 0 → Needs2 waiting (k.runs k.tickJ k.moveJ []) r) := by
  have p : pace r + 37120 ≤ 40 * 256 + 640 * n := by
    rcases h with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, b, p, _⟩
    · rw [a] at hA; cases hA
    · rw [a] at hA; cases hA
    · have := hurt_least b (by have := (r 0x747).toNat_lt; omega)
      unfold Pot at p; omega
  constructor
  · refine runs_needs (fun _ => trivial) (by simp) fun a b' c h1 h2 h3 => Kit.needs_of (b := b + 3) (fun _ => trivial) (fun d y h4 h5 => ?_) hl
    obtain ⟨rd, _⟩ := ready_tick h1 h2 h3
    obtain ⟨g', p', T'⟩ := sized_numbers (rd.drift.hale g) (T.congr rd.load) hl h4 h5 (.inl rfl)
    have := rd.drift.pace
    exact ⟨g', by omega, T'⟩
  · intro z0
    refine runs_needs (fun _ => trivial) (by simp) fun a b' c h1 h2 h3 => Kit.needs_of (b := b + 3) (fun _ => trivial) (fun d y h4 h5 => ?_) hl
    obtain ⟨rd, _⟩ := ready_tick h1 h2 h3
    obtain ⟨g', p', T'⟩ := moved_numbers (rd.drift.hale g) ((rd.keep _ (by decide)).trans z0) (by rw [rd.keep _ (by decide), hA]; decide)
      (T.congr rd.load) hl h4 h5 (.inl rfl)
    have := rd.drift.pace
    exact ⟨g', by omega, T'⟩

theorem Kit.need_count {N : Nat} (hN : 40 * 256 + 640 * N + 1024 ≤ 37120 + k.lane * 256) (hn : n < N) (T : Truck k.watch A.listEnd b s0 l r) (hl : l + 3 < 0xFF00) (g : Hale r) (z0 : r 0x70B = 0) (h8 : r 0x0E = 8)
    (hex : ∀ a ∈ ex, a = 0x756)
    (h : Pot 37120 n r ∨ ∃ F, Runner k.lane N F ∧ Open F n r ∧ r 0x74E ≠ 0) :
    Needs2 waiting (k.runs k.incJ k.moveJ ex) r := by
  refine runs_needs (fun _ => trivial) hex fun a b' c h1 h2 h3 => Kit.needs_of (b := b + 3) (fun _ => trivial) (fun d y h4 h5 => ?_) hl
  obtain ⟨rd, _⟩ := ready_inc h1 h2 h3
  have gc := rd.drift.hale g
  have zc : c 0x70B = 0 := (rd.keep _ (by decide)).trans z0
  have c8 : c 0x0E = 8 := (rd.keep _ (by decide)).trans h8
  have Tc := T.congr rd.load
  obtain ⟨g', p', T'⟩ := moved_numbers gc zc (by rw [c8]; decide) Tc hl h4 h5 (.inl rfl)
  have e := rd.drift.pace
  refine ⟨g', ?_, T'⟩
  rcases h with h | ⟨F, R, h, dk⟩
  · unfold Pot at h; omega
  · have S : Steer c := ⟨zc, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
    have P := paced_moved c8 (by rw [rd.keep _ (by decide)]; exact dk) S (Tc.world (by omega)) h4 h5.col (h5.same _ (by simp)) (.inl rfl) (v := y 0x57) (.inl rfl)
    have ex : readX c = { readX r with v := r 0x57 } := by rw [rd.drift.speeds, rd.keep _ (by decide)]
    rw [ex, e] at P
    exact R.short hn (R.move hn (h.run _ (.inl rfl)) P)

end

#print axioms Kit.anim_tail
#print axioms Kit.open_head
#print axioms Kit.open_tail
end Smb.Level.Play
