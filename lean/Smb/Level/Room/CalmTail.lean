import Smb.Level.Room.CalmClock

/-!
# The second half of a frame in `calm`: the enemies, the blocks, the game timer

`calm_tail`: from `$AEF6` to `$8178`, with `$0E = 8`, `$B5 = 1` and 100 or more on the game timer, the run is safe, `calm` holds at the end, and
none of his cells, of the block buffer and of `stateCells` changes. The game timer stays, or its control timer `$787` was 0 and is `$18` and the
count is one less (`Paid`).
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

/-- `RunGameTimer` takes a unit: `$787` is set from 0 to `$18`, and the digits go down by one. -/
def takeJoint : Joint calm :=
  ((resetJoint calm calm_reset).seq (digitsJoint calm calm_less (by decide) true fun _ => calm_clear) fun _ => trivial).rooted 0xF7

/-- `SaveAB` at `$AF67`: `lda $0A; sta $0D`. -/
def saveCases : List (Cells × Cells) := ([0, 0x40, 0x80, 0xC0] : List UInt8).map fun u => ([(0x0A, .set [u])], [(0x0D, .set [u])])

theorem calm_save : calm.casesOk (frameHints ++ "track a d\n") 0xAF67 0xAF6B 0xF9 [(0x0D, 0x0D)] saveCases = true := by native_decide
private theorem calm_buttons : (gAt calm.G 0x0A).sub (.set [0, 0x40, 0x80, 0xC0]) = true := by native_decide

/-- The buttons A and B are saved for the next frame. -/
def Saves (r r' : Ram) : Prop := r' 0x0D = r 0x0A ∧ ∀ a, a < 0x800 → a ≠ 0x0D → r' a = r a

theorem only_0D {a : UInt16} (hn : a ≠ 0x0D) : inRanges [(0x0D, 0x0D)] a = false := by
  simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false]
  bv_decide

def saveCut : Cut where
  pc := 0xAF67
  pre b := b.s == 0xF9 && b.p.sub (.set flags) && low b
  after b := [pastBox b 0xAF6B [(0x0D, 0x0D)] []]
  root := 0xF9

def saveJoint : Joint calm where
  cut := saveCut
  eff := Saves
  sound := by
    intro x c hpc hpre f _
    have hh := f.hold
    simp only [saveCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpre
    have k := VS.sub_sound calm_buttons (f.mem.glob 0x0A)
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at k
    refine (Area.cases calm_save (List.mem_map.2 ⟨_, k, rfl⟩)
      ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩ (mem_flags _ (VS.sub_sound h2 hh.p))
      (fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem]) f.mem).mono ?_
    rintro c' ⟨q, post⟩
    have same (a : UInt16) (ha : a < 0x800) (hn : a ≠ 0x0D) : c'.p.ram a = c.p.ram a := q.same a ha (only_0D hn)
    exact ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 q fun d hd => absurd hd List.not_mem_nil⟩,
      ⟨by simpa [VS.mem] using post _ (List.mem_singleton.2 rfl), same⟩, fun a ha => same a (by revert a; decide) (by revert a; decide)⟩

/-- The cuts: the test of `$787`, the unit taken, the return of `RunGameTimer`, the buttons saved. -/
def tailStations : List (Station calm) :=
  [(.must, forkJoint calm calm_limits 0xB764 clockAlts fun r _ => clockAlts_cover r, followed), (.opt, takeJoint, followed),
    (.must, markJointAt calm calm_limits 0xAF38, followed),
    (.must, saveJoint, followedHead)]

set_option maxRecDepth 100000 in
theorem calm_tail_ok : calm.tripOk calmTailHints none none followed (cuts2 tailStations) lastCalm [] = true := by native_decide

theorem tail_needs (r : Ram) : Needs2 followed tailStations r := by
  refine Needs2.trivial (fun j hj r => ?_) r
  simp only [tailStations, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl <;> trivial

/-- The game timer from `r` to `r'`: as it was, or `$787` was 0 and a unit is taken. -/
def Paid (r r' : Ram) : Prop :=
  (r' 0x787 = r 0x787 ∧ count r' = count r) ∨ (r 0x787 = 0 ∧ r' 0x787 = 0x18 ∧ count r = count r' + 1)

/-- What the second half does. -/
structure Behind (r r' : Ram) : Prop where
  same : ∀ a ∈ hisCells ++ bufferCells ++ stateCells, r' a = r a
  paid : Paid r r'
  saved : r' 0x0D = r 0x0A

private theorem away : ∀ a ∈ hisCells ++ bufferCells ++ stateCells,
    a < 0x800 ∧ inRanges (digitWrites 0xF7) a = false ∧ a ≠ 0x787 ∧ a ≠ 0x0D := by
  have h : ((hisCells ++ bufferCells ++ stateCells).all fun a => decide (a < 0x800) && !inRanges (digitWrites 0xF7) a && a != 0x787 && a != 0x0D) = true := by native_decide
  intro a ha
  have k := List.all_eq_true.1 h a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne] at k
  exact ⟨k.1.1.1, k.1.1.2, k.1.2, k.2⟩

private theorem still_same {r r' : Ram} (h : followed.Still r r') : (∀ a ∈ hisCells ++ bufferCells ++ stateCells, r' a = r a) ∧
    r' 0x787 = r 0x787 ∧ count r' = count r :=
  have k {a} (ha : a ∈ clockCells) : r' a = r a := h.1 a (List.mem_append_right _ ha)
  ⟨fun a ha => h.1 a (List.mem_append_left _ ha), k (by simp [clockCells]),
    count_eq ⟨k (by simp [clockCells]), k (by simp [clockCells]), k (by simp [clockCells])⟩⟩

theorem behind_of {r r' : Ram} (t : Trip true true followed (effs2 tailStations) r r') : Behind r r' := by
  -- behind the test of `$787`: a unit is taken, or not; then the return and the buttons
  have last {x y : Ram} (t : Trip true true followed (effs2 [((.must : Play.Kind), markJointAt calm calm_limits 0xAF38, followed),
        (.must, saveJoint, followedHead)]) x y) :
      (∀ a ∈ hisCells ++ bufferCells ++ stateCells, y a = x a) ∧ y 0x787 = x 0x787 ∧ count y = count x ∧ y 0x0D = x 0x0A := by
    rcases t with t | t | ⟨a, b, s, k, t⟩
    · cases t.1
    · cases t.1
    have k : b = a := k
    subst k
    rcases t with t | t | ⟨u, v, s', ⟨k1, k2⟩, t⟩
    · cases t.1
    · cases t.1
    have p := still_same s
    have q := still_same s'
    have e {i} (hi : i ∈ followed.held) : y i = v i := t.2.1 i (List.mem_append_left _ hi)
    have c {i} (hi : i ∈ clockCells) (lt : i < 0x800) (hn : i ≠ 0x0D) : y i = u i := (e (List.mem_append_right _ hi)).trans (k2 i lt hn)
    refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
    · obtain ⟨h1, _, _, h4⟩ := away i hi
      exact (e (List.mem_append_left _ hi)).trans ((k2 i h1 h4).trans ((q.1 i hi).trans (p.1 i hi)))
    · exact (c (by simp [clockCells]) (by decide) (by decide)).trans (q.2.1.trans p.2.1)
    · exact (count_eq ⟨c (by simp [clockCells]) (by decide) (by decide), c (by simp [clockCells]) (by decide) (by decide),
        c (by simp [clockCells]) (by decide) (by decide)⟩).trans (q.2.2.trans p.2.2)
    · have hA : (0x0A : UInt16) ∈ hisCells ++ bufferCells ++ stateCells := List.mem_append_left _ (List.mem_append_left _ (by decide))
      exact (t.2.1 _ (List.mem_append_right _ (by decide))).trans (k1.trans ((q.1 _ hA).trans (p.1 _ hA)))
  rcases t with t | t | ⟨a, b, s, k, t⟩
  · cases t.1
  · cases t.1
  have k : b = a := k
  subst k
  have p := still_same s
  have hA : (0x0A : UInt16) ∈ hisCells ++ bufferCells ++ stateCells := List.mem_append_left _ (List.mem_append_left _ (by decide))
  rcases t with t | t | ⟨x, y, s', k, t⟩
  · have q := last t.2
    exact ⟨fun i hi => (q.1 i hi).trans (p.1 i hi), .inl ⟨q.2.1.trans p.2.1, q.2.2.1.trans p.2.2⟩, q.2.2.2.trans (p.1 _ hA)⟩
  · cases t.1
  · have q := still_same s'
    have z := last t
    obtain ⟨m, e, l⟩ : ∃ m, Reset x m ∧ Less 0xF7 m y := k
    have cx : count m = count x := count_eq ⟨e.2.2 _ (by decide) (by decide), e.2.2 _ (by decide) (by decide), e.2.2 _ (by decide) (by decide)⟩
    have mid (i) (hi : i ∈ hisCells ++ bufferCells ++ stateCells) : y i = b i := by
      obtain ⟨h1, h2, h3, _⟩ := away i hi
      exact (l.same i h1 h2).trans ((e.2.2 i h1 h3).trans (q.1 i hi))
    refine ⟨fun i hi => ?_, .inr ⟨?_, ?_, ?_⟩, z.2.2.2.trans ((mid _ hA).trans (p.1 _ hA))⟩
    · obtain ⟨h1, h2, h3, _⟩ := away i hi
      exact (z.1 i hi).trans ((l.same i h1 h2).trans ((e.2.2 i h1 h3).trans ((q.1 i hi).trans (p.1 i hi))))
    · rw [← p.2.1, ← q.2.1]; exact e.1
    · exact z.2.1.trans ((l.same _ (by decide) (by decide)).trans e.2.1)
    · rw [z.2.2.1, ← l.one, cx, q.2.2, p.2.2]

/-- **The second half of a frame.** -/
theorem calm_tail {y : Box} (hy : y ∈ lastCalm) {c : Plan.Core} (f : calm.Fit y c) :
    Thru oneOne V c fun d => At 0x8178 0xFB d ∧ d.p.regs.p &&& 0x3C = 0x24 ∧ calm.Mem d.p.ram ∧ (d.p.ram 0x340 = 0 ∨ d.p.ram 0x773 = 6) ∧
      (∀ a ∈ saved, d.p.ram a = c.p.ram a) ∧ Behind c.p.ram d.p.ram := by
  have t := Area.trip calm_limits (fun i hi => absurd hi (by rw [calm_ext]; omega)) tailStations none followed lastCalm [] calm_tail_ok
    (.inl ⟨hy, rfl⟩) f (tail_needs _)
  rw [calm_spec] at t
  refine t.mono fun d t => ?_
  cases t with
  | done a b m e s t => exact ⟨a, b, m, e, s, behind_of t⟩
  | fit l e => cases e

#print axioms calm_tail
end Smb.Level.Room
