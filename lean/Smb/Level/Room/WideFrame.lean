import Smb.Level.Room.WideHead
import Smb.Level.Room.WideBehind
import Smb.Level.Play.Paced

/-!
# A handler run in the bonus room, whoever plays and whatever he does

`wide_frame`: from a state of `roomWide` in normal control, with 100 or more on the game timer, a handler run is safe, `roomWide` holds
again, and he is in normal control after a `Paced` step, or in the mouth of the side pipe, or has fallen out of the picture (`Went`).
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Bound.Opening33 (readX)

/-! ## What the area says -/
section
attribute [local irreducible] roomWide tidy

private theorem fixed : ([0x71A, 0x71C] : List UInt16).all (fun a => (gAt roomWide.G a).sub (.set [0])) = true := by native_decide
private theorem dry_cell : (gAt roomWide.G 0x74E).sub (.set [2]) = true := by native_decide
private theorem size_cells : ((gAt roomWide.G 0x754).sub (.set [0, 1]) && (gAt roomWide.G 0x714).sub (.set [0, 4]) &&
    (gAt roomWide.G mouthAt).sub (gAt tidy.G mouthAt)) = true := by native_decide
private theorem mouth_set : (match gAt tidy.G mouthAt with | .top => false | .set _ => true) = true := by native_decide

theorem wide_screen {r : Ram} (m : roomWide.Mem r) : r 0x71A = 0 ∧ r 0x71C = 0 := by
  have k {a : UInt16} (ha : a ∈ ([0x71A, 0x71C] : List UInt16)) : r a = 0 := by
    simpa [VS.mem] using VS.sub_sound (List.all_eq_true.1 fixed a ha) (m.glob a)
  exact ⟨k (by simp), k (by simp)⟩

theorem wide_dry {r : Ram} (m : roomWide.Mem r) : r 0x74E ≠ 0 := by
  have : r 0x74E = 2 := by simpa [VS.mem] using VS.sub_sound dry_cell (m.glob 0x74E)
  rw [this]; decide

/-- On the screen: at pixel -1 or 0 to 240. -/
theorem wide_place {r : Ram} (m : roomWide.Mem r) (s : shown (hc r) = true) : (r 0x6D = 0xFF ∧ r 0x86 = 0xFF) ∨ (r 0x6D = 0 ∧ r 0x86 ≤ 240) := by
  obtain ⟨h1, h2⟩ := wide_screen m
  simp only [shown, HC.D, HC.P, HC.L, hc, h1, h2, pos16, decide_eq_true_eq] at s
  generalize r 0x6D = p at *
  generalize r 0x86 = x at *
  bv_decide

/-! ## The list of places is complete -/

private theorem bytes {P : UInt8 → Bool} (h : allBytes.all P = true) (u : UInt8) : P u = true := List.all_eq_true.1 h u (Smb.Level.Play.mem_allBytes u)
private theorem rows : allBytes.all (fun u => u == 1 || (aboveIt.all fun d => d.2.mem u) || belowIt.all fun d => d.2.mem u) = true := by native_decide
private theorem columns : allBytes.all (fun u => !decide (u ≤ 240) ||
    ((spanSet 0 241).mem u && ((spanSet 0 195).mem u || (spanSet 195 5).mem u || (spanSet 216 16).mem u || (spanSet 232 9).mem u || (spanSet 200 16).mem u))) = true := by native_decide
private theorem heights : ([0xBC, 0xAE] : List Nat).all (fun y => allBytes.all fun u =>
    (spanSet y 16).mem u || (VS.set (allBytes.filter fun u => u.toNat < y || y + 16 ≤ u.toNat)).mem u) = true := by native_decide

theorem wide_cover {r : Ram} (m : roomWide.Mem r) (s : shown (hc r) = true) (st : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) : ∃ l ∈ wideAlts, ∀ d ∈ l, d.2.mem (r d.1) = true := by
  have sz := size_cells
  simp only [Bool.and_eq_true] at sz
  have z54 : r 0x754 = 0 ∨ r 0x754 = 1 := by simpa [VS.mem] using VS.sub_sound sz.1.1 (m.glob 0x754)
  have z14 : r 0x714 = 0 ∨ r 0x714 = 4 := by simpa [VS.mem] using VS.sub_sound sz.1.2 (m.glob 0x714)
  have zm := VS.sub_sound sz.2 (m.glob mouthAt)
  have one (h : r 0xB5 = 1) : ∀ d ∈ onScreen, d.2.mem (r d.1) = true := by
    intro d hd
    simp only [onScreen, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h]
    · simpa [VS.mem] using st
  have app {a b : Cells} (ha : ∀ d ∈ a, d.2.mem (r d.1) = true) (hb : ∀ d ∈ b, d.2.mem (r d.1) = true) : ∀ d ∈ a ++ b, d.2.mem (r d.1) = true :=
    fun d hd => (List.mem_append.1 hd).elim (ha d) (hb d)
  have cell {a : UInt16} {v : VS} (h : v.mem (r a) = true) : ∀ d ∈ [(a, v)], d.2.mem (r d.1) = true := by
    intro d hd; rw [List.mem_singleton.1 hd]; exact h
  have pair {a b : UInt16} {v w : VS} (h : v.mem (r a) = true) (h' : w.mem (r b) = true) : ∀ d ∈ [(a, v), (b, w)], d.2.mem (r d.1) = true :=
    app (cell h) (cell h')
  have at0 (h : r 0x6D = 0) {a n : Nat} (hx : (spanSet a n).mem (r 0x86) = true) : ∀ d ∈ xSpan a n, d.2.mem (r d.1) = true :=
    pair (by simp [VS.mem, h]) hx
  have at1 (h : r 0x6D = 0xFF ∧ r 0x86 = 0xFF) : ∀ d ∈ leftOf, d.2.mem (r d.1) = true := pair (by simp [VS.mem, h.1]) (by simp [VS.mem, h.2])
  have bx := bytes columns (r 0x86)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at bx
  have by_ := bytes rows (r 0xB5)
  simp only [Bool.or_eq_true, beq_iff_eq] at by_
  have low {b : Cells} (hb : ∀ d ∈ b, d.2.mem (r d.1) = true) (hl : ∀ x ∈ [leftOf, xSpan 0 241], x ++ b ∈ wideAlts) :
      ∃ l ∈ wideAlts, ∀ d ∈ l, d.2.mem (r d.1) = true := by
    rcases wide_place m s with h | ⟨h, le⟩
    · exact ⟨_, hl _ (by simp), app (at1 h) hb⟩
    · exact ⟨_, hl _ (by simp), app (at0 h (bx.resolve_left (· le)).1) hb⟩
  rcases by_ with (h1 | ha) | hb
  · have o := one h1
    rcases wide_place m s with h | ⟨h, le⟩
    · exact ⟨leftOf ++ onScreen, by simp [wideAlts], app (at1 h) o⟩
    rcases (bx.resolve_left (· le)).2 with (((hx | hx) | hx) | hx) | hx
    · exact ⟨xSpan 0 195 ++ onScreen, by simp [wideAlts], app (at0 h hx) o⟩
    · exact ⟨xSpan 195 5 ++ onScreen, by simp [wideAlts], app (at0 h hx) o⟩
    · exact ⟨xSpan 216 16 ++ onScreen, by simp [wideAlts], app (at0 h hx) o⟩
    · exact ⟨xSpan 232 9 ++ onScreen, by simp [wideAlts], app (at0 h hx) o⟩
    -- his head is in the pipe's column
    obtain ⟨sy, hsy, hs, hh⟩ : ∃ sy ∈ headSizes, (∀ d ∈ sy.1, d.2.mem (r d.1) = true) ∧ sy.2 ∈ ([0xBC, 0xAE] : List Nat) := by
      rcases z54 with e | e
      · rcases z14 with e' | e'
        · exact ⟨_, List.mem_cons_self, pair (by simp [VS.mem, e]) (by simp [VS.mem, e']), by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), pair (by simp [VS.mem, e]) (by simp [VS.mem, e']), by simp⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, cell (by simp [VS.mem, e]), by simp⟩
    have hy := bytes (List.all_eq_true.1 heights _ hh) (r 0xCE)
    simp only [Bool.or_eq_true] at hy
    have mem {l : Cells} (hl : l ∈ [[(0xCE, spanSet sy.2 16), (mouthAt, .set [0x1F])], [(0xCE, spanSet sy.2 16), (mouthAt, noMouth (gAt tidy.G mouthAt))],
        [((0xCE : UInt16), VS.set (allBytes.filter fun u => u.toNat < sy.2 || sy.2 + 16 ≤ u.toNat))]]) : xSpan 200 16 ++ onScreen ++ sy.1 ++ l ∈ wideAlts :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨sy, hsy, List.mem_map.2 ⟨l, hl, rfl⟩⟩))
    have base := app (app (at0 h hx) o) hs
    rcases hy with hy | hy
    · by_cases t : r mouthAt = 0x1F
      · exact ⟨_, mem List.mem_cons_self, app base (pair hy (by simp [VS.mem, t]))⟩
      · refine ⟨_, mem (List.mem_cons_of_mem _ List.mem_cons_self), app base (pair hy ?_)⟩
        have st := mouth_set
        cases e : gAt tidy.G mouthAt with
        | top => rw [e] at st; cases st
        | set l =>
          rw [e] at zm
          simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at zm
          simp only [noMouth, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_filter, bne_iff_ne, ne_eq]
          exact ⟨zm, t⟩
    · exact ⟨_, mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), app base (cell hy)⟩
  · exact low (cell (by simpa [aboveIt] using ha)) fun x hx => List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, List.mem_cons_self⟩)
  · exact low (cell (by simpa [belowIt] using hb)) fun x hx =>
      List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, List.mem_cons_of_mem _ List.mem_cons_self⟩)
end

/-! ## The frame -/

/-- Normal control in the room. -/
structure Roams (r : Ram) : Prop where
  eight : r 0x0E = 8
  timer : r 0x747 = 0
  size : r 0x70B = 0
  way : r 0x6DE = 0
  hale : Hale r

theorem Roams.state {r : Ram} (h : Roams r) (n : nine.mem (r 0x7F8) = true) : ∀ d ∈ wideState, d.2.mem (r d.1) = true := by
  simp only [wideState, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨by simp [VS.mem, h.eight], by simp [VS.mem, h.timer], by simp [VS.mem, h.size], n, by simp [VS.mem, h.way]⟩

/-- Where a frame takes him. -/
inductive Went (r r' : Ram) : Prop
  | roams (h : Roams r') (paced : ∀ v, v = r' 0x57 ∨ v = 0 → Paced (readX r) (pace r) { readX r' with v } (pace r'))
  | pipe (two : r' 0x0E = 2) (stands : r' 0x1D = 0) (high : r' 0xB5 = 1) (way : r' 0x6DE = 0xA0 ∨ r' 0x6DE = 0)
      (hale : Hale r') (far : 195 ≤ place r' ∧ place r' < 256) (paced : Paced (readX r) (pace r) (readX r') (pace r'))
  | fell (six : r' 0x0E = 6)

/-- The game timer over a frame. -/
structure Ticked (r r' : Ram) : Prop where
  left : Play.left r ≤ Play.left r' + 1
  small : r 0x787 ≤ 0x18 → r' 0x787 ≤ 0x18

/-- Up to his routine. -/
structure Waited (r a : Ram) : Prop where
  held : ∀ i ∈ wideDown.held, i ∉ clockCells → a i = r i
  left : Play.left r ≤ Play.left a + 1
  small : r 0x787 ≤ 0x18 → a 0x787 ≤ 0x18

private theorem down_cells : ∀ i ∈ wideDown.held, i ∈ clockCells ∨ (i < 0x800 ∧ inRanges clockRanges i = false) := by decide
private theorem down_wait : ∀ i ∈ wideDown.held, i ∈ wideWait.held := by decide
private theorem own_down : ∀ i ∈ mine ++ [0x57, 0x9F, 0x433, 0x1D, 0x0E, 0x747, 0x70B, 0x74E], i ∈ wideDown.held ∧ i ∉ clockCells := by decide

theorem left_same {a b : Ram} (h : ∀ i ∈ clockCells, b i = a i) : Play.left b = Play.left a := by
  unfold Play.left
  rw [count_eq ⟨h _ (by decide), h _ (by decide), h _ (by decide)⟩, h 0x787 (by decide)]

theorem waited_of {r x y a : Ram} (s : wideWait.Still r x) (l : Lowered x y) (s' : wideDown.Still y a) : Waited r a := by
  have c1 := left_same (a := r) (b := x) fun i hi => s.1 i (by revert i; decide)
  have c2 := left_same (a := y) (b := a) fun i hi => s'.1 i (by revert i; decide)
  have e1 : x 0x787 = r 0x787 := s.1 _ (by decide)
  have e2 : a 0x787 = y 0x787 := s'.1 _ (by decide)
  refine ⟨fun i hi hn => ?_, by rw [← c1, c2]; exact l.left, fun h => by rw [e2]; exact l.small (by rw [e1]; exact h)⟩
  obtain ⟨lt, no⟩ := (down_cells i hi).resolve_left hn
  exact (s'.1 i hi).trans ((l.same i lt no).trans (s.1 i (down_wait i hi)))

theorem Waited.drift {r a : Ram} (w : Waited r a) : Drift r a :=
  .of_same fun i hi => by
    have := own_down i (by revert hi; revert i; decide)
    exact w.held i this.1 this.2

theorem Waited.steer {r a : Ram} (w : Waited r a) (h : Roams r) : Steer a := by
  have g := w.drift.hale h.hale
  have e := own_down 0x70B (by decide)
  exact ⟨(w.held _ e.1 e.2).trans h.size, g.firm.edge, g.firm.shown, g.firm.speed, g.firm.falls⟩

theorem Waited.keep {r a : Ram} (w : Waited r a) {i : UInt16} (hi : i ∈ ([0x0E, 0x747, 0x70B, 0x74E, 0x57] : List UInt16)) : a i = r i := by
  have e := own_down i (by revert hi; revert i; decide)
  exact w.held _ e.1 e.2

section
attribute [local irreducible] roomWide

theorem wide_world {a : Ram} (m : roomWide.Mem a) : (hc a).L < 0xFF00 := by
  obtain ⟨h1, h2⟩ := wide_screen m
  simp only [HC.L, hc, h1, h2, pos16]
  decide

/-- The screen's place is in the cells that are followed. -/
theorem Waited.world {r a : Ram} (w : Waited r a) (m : roomWide.Mem r) : (hc a).L < 0xFF00 := by
  have k := wide_world m
  have d := w.drift
  have e1 := d.own 0x71A (by decide)
  have e2 := d.own 0x71C (by decide)
  simp only [HC.L, hc, e1, e2] at k ⊢
  exact k

theorem wide_head_needs {r : Ram} (h : Roams r) (m : roomWide.Mem r) : Needs2 wideWait wideHead r := by
  refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
  have e : b = a := e
  subst e
  refine ⟨fun e => (by cases e), fun x s' => ⟨trivial, fun y l => ?_⟩⟩
  refine ⟨fun e => (by cases e), fun a s'' => ⟨⟨trivial, fun q mq st => ?_⟩, fun q _ => ?_⟩⟩
  · have w := waited_of (s.trans s') l s''
    have eight : a 0x0E = 8 := (w.keep (by simp)).trans h.eight
    have k := body_moved (by rw [eight]; decide) (w.steer h) (w.world m) st (.refl _ _) rfl (.inl rfl)
    exact wide_cover mq k.1.firm.shown k.1.firm.falls.state
  · refine Needs2.trivial (fun j hj r => ?_) q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> trivial

theorem wide_kinds : roomWide.Kinds wideWait.held wideState (0xAEF6, lastWide) wideWait wideHead tailed wideTail where
  start := wide_start
  gate := ⟨_, wide_gate⟩
  head := ⟨_, wide_head_ok⟩
  tail := ⟨_, wide_tail_ok⟩
  within := by native_decide
  ext := fun i hi => absurd hi (by rw [wide_ext]; omega)
  low := by native_decide
end

private theorem move_col {b y : Ram} (h : wideMove.Still b y) : colliding.Still b y := by
  refine ⟨fun a ha => h.1 a (by revert ha; revert a; decide), fun c hc => ?_⟩
  simp only [colliding, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact h.2 _ (by simp [wideMove, airs])
  · exact h.2 _ (by simp [wideMove, airs])
  · exact h.2 _ (by simp [wideMove, airs])
  · refine (h.2 (0x0E, .set [2, 6]) (by simp [wideMove])).imp id fun k => ?_
    have k : y 0x0E = 2 ∨ y 0x0E = 6 := by simpa [VS.mem] using k
    rcases k with k | k <;> simp [VS.mem, k]

private theorem move_drift {z s : Ram} (h : wideMove.Still z s) : Drift z s :=
  drift_of (by decide) (.inl (by decide)) (fun c hc => .inr (List.mem_append_left _ hc)) h

private theorem push_cells : ∀ i ∈ clockCells ++ [0x747, 0x70B], i ∈ wideMove.held ∧ i ∉ Push.pushed ∧ i < 0x800 ∧ inRanges moveRanges i = false := by decide

/-- Behind his routine, up to the enemies. -/
theorem wide_after {b s : Ram} (t : Trip false true wideMove (effs2 (wideHead.drop 3)) b s) :
    ∃ y z, wideMove.Still b y ∧ (z = y ∨ Push.Pushed y z) ∧ wideMove.Still z s := by
  have last {u : Ram} (s0 : wideMove.Still b u) (t : Trip false true wideMove (effs2 (wideHead.drop 4)) u s) :
      ∃ y z, wideMove.Still b y ∧ (z = y ∨ Push.Pushed y z) ∧ wideMove.Still z s := by
    rcases Trip.opt t with t | ⟨y, z, g1, g2, t⟩
    · exact ⟨u, u, s0, .inl rfl, t.2⟩
    · exact ⟨y, z, s0.trans g1, .inr g2, t.2⟩
  rcases Trip.opt t with t | ⟨y, z, g1, g2, t⟩
  · exact last (.refl _ _) t
  · have g2 : z = y := g2
    subst g2
    exact last g1 t

private theorem known_one {l : Cells} {s : Ram} (k : ∀ d ∈ (lastBox l).cells, d.2.mem (s d.1) = true) {a : UInt16} {v : List UInt8}
    (h : ((lastBox l).cells.any fun c => c.1 == a && c.2.sub (.set v)) = true) : s a ∈ v := by
  obtain ⟨c, hc, q⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at q
  rw [← q.1]
  simpa [VS.mem] using VS.sub_sound q.2 (k c hc)

theorem went_of {r r' : Ram} (h : Roams r) (m : roomWide.Mem r)
    (hv : Halves lastWide wideWait (effs2 wideHead) tailed (effs2 wideTail) r r') : Went r r' ∧ Ticked r r' := by
  rcases hv with t | ⟨s, kn, t, t'⟩
  · -- a paused frame
    obtain ⟨a, b, s1, k, t⟩ := Trip.must t
    have k : b = a := k
    subst k
    rcases Trip.gate t with s2 | ⟨x, y, _, _, t⟩
    · have st := s1.trans s2
      have d : Drift r r' := .of_same fun i hi => st.1 i (by revert hi; revert i; decide)
      have e {i} (hi : i ∈ wideWait.held) : r' i = r i := st.1 i hi
      refine ⟨.roams ⟨(e (by decide)).trans h.eight, (e (by decide)).trans h.timer, (e (by decide)).trans h.size, (e (by decide)).trans h.way,
        d.hale h.hale⟩ fun v hv => ?_, ⟨?_, ?_⟩⟩
      · rw [d.speeds, d.pace]
        exact paced_rest (x := readX r) (hv.imp (fun q => q.trans (e (by decide))) id)
      · rw [left_same (a := r) (b := r') fun i hi => e (by revert hi; revert i; decide)]; omega
      · rw [e (by decide)]; exact id
    · exact absurd t fun t => Trip.not_whole t (by decide)
  · obtain ⟨a0, a1, s1, k, t⟩ := Trip.must t
    have k : a1 = a0 := k
    subst k
    obtain ⟨x, y, s2, l, t⟩ := Trip.goes t
    obtain ⟨a, b, s3, st, t⟩ := Trip.each t
    have st : Stepped a b := st
    have w := waited_of (s1.trans s2) l s3
    obtain ⟨y1, z, g1, g2, g3⟩ := wide_after t
    have q := after_of t'
    have eight : a 0x0E = 8 := (w.keep (by simp)).trans h.eight
    have S := w.steer h
    have bm := body_moved (by rw [eight]; decide) S (w.world m) st (move_col g1) (g1.1 _ (by decide)) g2
    have d1 := move_drift g3
    have d2 : Drift s r' := .of_same fun i hi => q.same i (by revert hi; revert i; decide)
    have d3 := d1.trans d2
    have keep {i} (hi : i ∈ clockCells ++ [0x747, 0x70B]) : s i = a i := by
      obtain ⟨p1, p2, p3, p4⟩ := push_cells i hi
      have e : z i = y1 i := by
        rcases g2 with rfl | p
        · rfl
        · exact p.1 i p2
      exact (g3.1 i p1).trans (e.trans ((g1.1 i p1).trans (st.same i p3 p4)))
    have tick : Ticked r r' := by
      have e := left_same (a := a) (b := s) fun i hi => keep (List.mem_append_left _ hi)
      obtain ⟨p1, _, p3⟩ := q.paid.clocked
      refine ⟨by rw [← p1, e]; exact w.left, fun h => p3 ?_⟩
      rw [keep (by decide)]; exact w.small h
    refine ⟨?_, tick⟩
    have same {i} (hi : i ∈ behindCells) := q.same i hi
    obtain ⟨bx, hb, kc⟩ := kn
    have P {v : UInt8} (hv : v = r' 0x57 ∨ v = 0) : Paced (readX r) (pace r) { readX r' with v } (pace r') := by
      have P := paced_moved eight (by rw [w.keep (i := 0x74E) (by simp)]; exact wide_dry m) S (w.world m) st (move_col g1) (g1.1 _ (by decide)) g2 (v := v) (by
        rcases hv with rfl | rfl
        · exact d3.speed
        · exact .inr rfl)
      have ex : readX a = { readX r with v := r 0x57 } := by rw [w.drift.speeds, w.keep (i := 0x57) (by simp)]
      rw [ex, w.drift.pace] at P
      rw [d3.speeds, d3.pace]; exact P
    simp only [lastWide, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · have e8 : s 0x0E = 8 := by simpa using known_one kc (a := 0x0E) (v := [8]) (by native_decide)
      have e6 : s 0x6DE = 0 := by simpa using known_one kc (a := 0x6DE) (v := [0]) (by native_decide)
      refine .roams ⟨(same (by decide)).trans e8, ?_, ?_, (same (by decide)).trans e6, d3.hale bm.1⟩ fun v hv => ?_
      · exact (same (by decide)).trans ((keep (by decide)).trans ((w.keep (by simp)).trans h.timer))
      · exact (same (by decide)).trans ((keep (by decide)).trans ((w.keep (by simp)).trans h.size))
      · exact P hv
    · have e2 : s 0x0E = 2 := by simpa using known_one kc (a := 0x0E) (v := [2]) (by native_decide)
      have e1 : s 0x1D = 0 := by simpa using known_one kc (a := 0x1D) (v := [0]) (by native_decide)
      have e5 : s 0xB5 = 1 := by simpa using known_one kc (a := 0xB5) (v := [1]) (by native_decide)
      have e6 : s 0x6DE = 0xA0 ∨ s 0x6DE = 0 := by simpa using known_one kc (a := 0x6DE) (v := [0xA0, 0]) (by native_decide)
      have ep : s 0x6D = 0 := by simpa using known_one kc (a := 0x6D) (v := [0]) (by native_decide)
      have ex : 195 ≤ s 0x86 := by
        have k := known_one kc (a := 0x86) (v := (List.range 46).map fun i => (195 + i).toUInt8) (by native_decide)
        have : ∀ u ∈ (List.range 46).map fun i => (195 + i).toUInt8, 195 ≤ u := by decide
        exact this _ k
      refine .pipe ((same (by decide)).trans e2) ((same (by decide)).trans e1) ((same (by decide)).trans e5) ?_ (d3.hale bm.1) ?_ (P (.inl rfl))
      · rw [same (i := 0x6DE) (by decide)]; exact e6
      · have h1 : r' 0x6D = 0 := (same (by decide)).trans ep
        have h2 : r' 0x86 = s 0x86 := same (by decide)
        rw [← h2] at ex
        have := UInt8.le_iff_toNat_le.1 ex
        have lt := (r' 0x86).toNat_lt
        have e : place r' = (r' 0x86).toNat := by simp [place, HC.P, hc, h1, pos16]
        rw [e]; exact ⟨this, lt⟩
    · have e6 : s 0x0E = 6 := by simpa using known_one kc (a := 0x0E) (v := [6]) (by native_decide)
      exact .fell ((same (by decide)).trans e6)

section
attribute [local irreducible] roomWide
/-- **One handler run in the bonus room**, for any size and either player. -/
theorem wide_frame {c : Plan.Core} (e : Entry roomWide.Between c) (h : Roams c.p.ram) (n : nine.mem (c.p.ram 0x7F8) = true) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' →
      n = 1 ∧ Entry roomWide.Between c' ∧ Went c.p.ram c'.p.ram ∧ Ticked c.p.ram c'.p.ram := by
  have t := wide_kinds.route e (h.state n) (wide_head_needs h e.ram.mem) fun s _ _ _ => wide_tail_needs s
  rw [wide_spec] at t
  refine ⟨t.1, fun n c' k => ?_⟩
  obtain ⟨n1, e'⟩ := t.2 n c' k
  exact ⟨n1, { e' with ram := e'.ram.1 }, went_of h e.ram.mem e'.ram.2⟩
end

#print axioms wide_frame
end Smb.Level.Room
