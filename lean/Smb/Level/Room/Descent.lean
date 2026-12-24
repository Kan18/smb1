import Smb.Level.Room.DescentTail
import Smb.Level.Room.Load
import Smb.Level.Aligned

/-!
# The way down the bonus pipe in 1-1

From the first handler entry with `$0E = 3` (`Sinking`) to the end of the descent (`Leaving`), at least 48 charges later. Every
handler run on the way is safe and 1-1 is not left. The game may be paused for as long as the player likes; enemies, blocks and
the level loader go on, and the screen may scroll.

A frame that is not paused takes 1 off the count `$6DE`, and the one in which it gets to 0 is the last (`$B20B` to `$B21B`).
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-! ## A frame that is not the last -/

theorem going_kinds : descent.Kinds going.held stGoing (0xAEF6, lastGoing) going goingHead going goingTail where
  start := descent_start
  gate := ⟨_, descent_gate⟩
  head := ⟨_, descent_head⟩
  tail := ⟨_, descent_tail⟩
  within := by native_decide
  ext := Area.routine descent_loader
  low := descent_low

theorem others {r r' : Ram} (h : Scroll.Scrolled r r') {i : UInt16} (hi : i ∉ Scroll.moved) : r' i = r i := by
  obtain ⟨_, _, _, _, o⟩ := h
  exact o i hi

/-- A head that does not get past the gate leaves everything that is followed alone: the game is paused. -/
theorem paused {m m' : Follow} {R : Ram → Ram → Prop} {es : List (Smb.Level.Play.Kind × (Ram → Ram → Prop) × Follow)} {r r' : Ram}
    (t : Trip true false m ((.must, fun r r' => r' = r, m) :: (.gate, R, m') :: es) r r') (h : ∀ s ∈ es, s.1 ≠ .gate) : m.Still r r' := by
  obtain ⟨a0, a, h1, h2, t⟩ := Trip.must t
  have h2 : a = a0 := h2
  subst h2
  rcases t.gate with t | ⟨_, _, _, _, t⟩
  · exact h1.trans t
  · exact (t.not_whole h).elim

theorem going_head {r s : Ram} (t : Trip false true going (effs2 goingHead) r s) :
    2 ≤ r 0x6DE ∧ s 0x6DE = r 0x6DE - 1 ∧ ∀ i ∈ untouched, s i = r i := by
  obtain ⟨a0, a, h1, h2, t⟩ := Trip.must t
  have h2 : a = a0 := h2
  subst h2
  obtain ⟨c0, c, h3, h4, t⟩ := t.goes
  have h4 : c = c0 := h4
  subst h4
  have h := h1.trans h3
  have fin {x : Ram} (e : ∀ i ∈ 0x6DE :: untouched, x i = r i) (t : Trip false true going [(.must, CountDown, going)] x s) :
      2 ≤ r 0x6DE ∧ s 0x6DE = r 0x6DE - 1 ∧ ∀ i ∈ untouched, s i = r i := by
    obtain ⟨y, z, g1, ⟨g2, g3, g4⟩, _, g5⟩ := Trip.must t
    have k {i : UInt16} (hi : i ∈ 0x6DE :: untouched) : y i = r i := (g1.1 i (List.mem_append_right _ hi)).trans (e i hi)
    have l {i : UInt16} (hi : i ∈ 0x6DE :: untouched) : s i = z i := g5.1 i (List.mem_append_right _ hi)
    rw [k (by simp)] at g2 g3
    exact ⟨g2, (l (by simp)).trans g3, fun i hi => (l (List.mem_cons_of_mem _ hi)).trans
      ((g4 _ (by revert i; decide)).trans (k (List.mem_cons_of_mem _ hi)))⟩
  have e : ∀ i ∈ 0x6DE :: untouched, c i = r i := fun i hi => h.1 i (List.mem_append_right _ hi)
  rcases Trip.opt t with t | ⟨x, y, g1, g2, t⟩
  · exact fin e t
  · refine fin (fun i hi => ?_) t
    exact (others g2 (by revert i; decide)).trans ((g1.1 i (List.mem_append_right _ hi)).trans (e i hi))

/-- What a frame that is not the last does: nothing, if the game is paused, or the count goes down by 1. -/
theorem going_frame {r r' : Ram} (h : Halves lastGoing going (effs2 goingHead) going (effs2 goingTail) r r') :
    (r' 0x6DE = r 0x6DE ∨ 2 ≤ r 0x6DE ∧ r' 0x6DE = r 0x6DE - 1) ∧ ∀ i ∈ untouched, r' i = r i := by
  rcases h with t | ⟨s, _, t1, t2⟩
  · have s := paused (es := effs2 (goingHead.drop 2)) t (by decide)
    exact ⟨.inl (s.1 _ (by decide)), fun i hi => s.1 i (by revert i; decide)⟩
  · obtain ⟨g1, g2, g3⟩ := going_head t1
    obtain ⟨x, y, h1, ⟨_, h3⟩, _, h4⟩ := Trip.must t2
    have k {i : UInt16} (hi : i ∈ 0x6DE :: untouched) : r' i = s i :=
      (h4.1 i (List.mem_append_right _ hi)).trans ((h3 i hi).trans (h1.1 i (List.mem_append_right _ hi)))
    exact ⟨.inr ⟨g1, (k (by simp)).trans g2⟩, fun i hi => (k (List.mem_cons_of_mem _ hi)).trans (g3 i hi)⟩

theorem going_run {c : Plan.Core} (e : Entry descent.Between c) (two : 2 ≤ c.p.ram 0x6DE) :
    Safe descent.spec c ∧ ∀ n c', Tick descent.spec c n c' → n = 1 ∧
      Entry (fun r => descent.Between r ∧ Halves lastGoing going (effs2 goingHead) going (effs2 goingTail) c.p.ram r) c' := by
  refine going_kinds.route e (fun d hd => ?_) (Needs2.trivial (fun j hj r => ?_) _) fun s _ _ t => ?_
  · rw [List.mem_singleton.1 hd]
    have k := (small_mem (n := 0x31) (by decide)).1 (VS.sub_sound descent_counts (e.ram.mem.glob 0x6DE))
    have := UInt8.le_iff_toNat_le.1 two
    have e2 : (2 : UInt8).toNat = 2 := rfl
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
    refine ⟨(c.p.ram 0x6DE).toNat - 2, by omega, ?_⟩
    rw [show (c.p.ram 0x6DE).toNat - 2 + 2 = (c.p.ram 0x6DE).toNat by omega]; exact UInt8.ofNat_toNat
  · simp only [goingHead, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> exact True.intro
  · exact ⟨fun h => (by cases h), fun x h => ⟨True.intro, fun _ _ => True.intro⟩⟩

/-! ## The last frame -/

/-- What the last frame leaves: a state `z` of the area at `$B218`, but for `$772` and `$722`, which are 0. -/
def Over (r r' : Ram) : Prop := ∃ z, descent.Mem z ∧ Knows lastDown z ∧ Closed z r' ∧ ∀ i ∈ untouched, z i = r i

def Stays (r r' : Ram) : Prop := descent.Mem r' ∧ (r' 0x340 = 0 ∨ r' 0x773 = 6) ∧ going.Still r r'

theorem lastHead_free : ∀ j ∈ lastHead, ∀ r, j.2.1.need r := fun j hj r => by
  simp only [lastHead, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> exact True.intro

theorem closing_head {r z : Ram} (t : Trip false true going (effs2 lastHead) r z) : ∀ i ∈ untouched, z i = r i := by
  obtain ⟨a0, a, h1, h2, t⟩ := Trip.must t
  have h2 : a = a0 := h2
  subst h2
  obtain ⟨c0, c, h3, h4, t⟩ := t.goes
  have h4 : c = c0 := h4
  subst h4
  have h := h1.trans h3
  have e : ∀ i ∈ closing.held, c i = r i := fun i hi => h.1 i (by revert i; decide)
  have fin : ∀ i ∈ closing.held, z i = r i := by
    rcases Trip.opt t with ⟨_, t⟩ | ⟨x, y, g1, g2, _, t⟩
    · exact fun i hi => (t.1 i hi).trans (e i hi)
    · exact fun i hi => (t.1 i hi).trans ((others g2 (by revert i; decide)).trans ((g1.1 i hi).trans (e i hi)))
  exact fin

theorem last_body {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (one : c.p.ram 0x6DE = 1) (mm : descent.Mem c.p.ram) :
    Thru descent.spec [] c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧
      (Stays c.p.ram c'.p.ram ∨ Over c.p.ram c'.p.ram) := by
  have hl := descent_limits
  have ext := Area.routine descent_loader
  refine (Area.start descent_start h hf h2 mm).bind fun c1 R => ?_
  have w1 {a : UInt16} (ha : a ∈ going.held) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have f1 : descent.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) hl ext _ _ _ _ descent_gate (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f2⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  have w2 {a : UInt16} (ha : a ∈ going.held) : c2.p.ram a = c.p.ram a := (t.2.1 a ha).trans (w1 ha)
  have s2 : ∀ a ∈ saved, c2.p.ram a = c.p.ram a := fun a ha => (same a ha).trans (R.same a (List.mem_append_left _ ha))
  have still : going.Still c.p.ram c2.p.ram := ⟨fun a ha => w2 ha, fun _ h => absurd h List.not_mem_nil⟩
  have f2' : descent.Fit (gateBox stLastGo) c2 := by
    refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
    rcases List.mem_append.1 (mem_sorted hd) with hd | hd
    · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
    · rw [List.mem_singleton.1 hd]
      show (VS.set [1]).mem (c2.p.ram 0x6DE) = true
      rw [w2 (by decide), one]; rfl
  refine (Thru.drop (Area.trip hl ext _ _ _ _ _ descent_lastHead (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f2' (Needs2.trivial lastHead_free _))).bind fun c3 T => ?_
  replace T := T.after s2 still
  cases T with
  | done a b d e s t => exact Thru.here a.bad (d.quiet hl) ⟨a, b, s, .inl ⟨d, e, paused (es := effs2 (lastHead.drop 2)) t (by decide)⟩⟩
  | fit l e box s t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f3⟩ := box
  have kn : Knows lastDown c3.p.ram := ⟨y, hy, f3.hold.cells⟩
  have ctrl : c3.p.ram 0x778 < 0x80 := by
    have := (small_mem (n := 0x80) (by decide)).1 (VS.sub_sound descent_low (f3.mem.glob 0x778))
    exact UInt8.lt_iff_toNat_lt.2 this
  have late : ∀ a, (gAt (lateG descent.world descent.level descent.ev) a).mem (c3.p.ram a) = true := by
    intro a
    by_cases ha : a < 0x800
    · have := List.all_eq_true.1 descent_late a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 ha))
      rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at this
      exact VS.sub_sound this (f3.mem.glob a)
    · rw [gAt_out (lateG_facts _ _ _).2.2.1 ha]; rfl
  have hh := f3.hold
  have hold : Holds (fun _ => true) (lateG descent.world descent.level descent.ev) c3.p.ram y c3.p :=
    ⟨hh.pc, hh.sp, hh.a, hh.x, hh.y, hh.p, hh.i, hh.bad, hh.cells, late, fun _ _ => rfl⟩
  refine (Thru.drop (down (List.all_eq_true.1 descent_down y hy) f3.code f3.ctrl hold ctrl)).mono ?_
  rintro c4 ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun a ha => ?_, .inr ⟨_, f3.mem, kn, h3, closing_head t⟩⟩
  exact (h3.2.2 a (by revert a; decide) (by revert a; decide) (by revert a; decide)).trans (s a ha)

theorem last_run {c : Plan.Core} (he : Entry descent.Between c) (one : c.p.ram 0x6DE = 1) :
    Safe descent.spec c ∧ ∀ n c', Tick descent.spec c n c' → n = 1 ∧
      Entry (fun r => (descent.Between r ∧ going.Still c.p.ram r) ∨ (Over c.p.ram r ∧ r 0x1FD = c.p.ram 0x1FD)) c' := by
  have quiet : descent.spec.out c.p.ram = false := he.ram.mem.quiet descent_limits
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
  subst ht
  have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (fun _ _ => rfl) trivial
  have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
  have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
  have body := last_body (c := (Mach.run 5 t).core) head.here q5
    (by rw [ram5]; exact he.ram.two) (by rw [ram5]; exact one) (by rw [ram5]; exact he.ram.mem)
  rw [ram5] at body
  intro j hcl
  rcases body δ (Mach.run 5 t) rfl j hcl with stop | ⟨m, hm, s, here, _, same, d⟩
  · exact Or.inl stop
  · refine Or.inr ⟨m, hm, s, here, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rcases d with ⟨d1, d2, d3⟩ | d
      · exact .inl ⟨⟨d1, d2, by rw [same _ (by decide)]; exact he.ram.decimal⟩, d3⟩
      · exact .inr ⟨d, same _ (by decide)⟩
    · rw [same _ (by decide)]; exact he.frame.saved.1
    · rw [same _ (by decide)]; exact he.frame.saved.2.1
    · rw [same _ (by decide)]; exact he.frame.saved.2.2
    · refine UInt8.lt_iff_toNat_lt.2 ((small_mem (n := 0x80) (by decide)).1 (VS.sub_sound descent_low ?_))
      rcases d with ⟨d1, _⟩ | ⟨z, d1, _, d3, _⟩
      · exact d1.glob 0x778
      · rw [d3.2.2 0x778 (by decide) (by decide) (by decide)]; exact d1.glob 0x778

/-! ## The end -/

/-- The cells of `leaveG` that the area's sets do not give. -/
def openCells : Cells := [(0x1FE, .set [0x57]), (0x1FF, .set [0x80]), (0x340, .set [0]), (0x722, .set [0]), (0x752, .set [1]), (0x772, .set [0]),
  (0x773, .set [0]), (0x776, .set [0, 0x80]), (0x7C7, below 50)]

/-- What `lastDown` says. -/
def downCells : Cells := [(0x1F8, .set [0xF5]), (0x1F9, .set [0xAE]), (0x1FA, .set [0x77]),
  (0x1FB, .set [0x81]), (0x340, .set [0]), (0x752, .set [1]), (0x773, .set [0]), (0x776, .set [0, 0x80])]

theorem leave_open : openCells.all (fun d => d.2.sub (gAt leaveG d.1)) = true := by native_decide
theorem leave_closed : (List.range 0x800).all (fun n => openCells.any (·.1 == n.toUInt16) ||
    (gAt descent.G n.toUInt16).sub (gAt leaveG n.toUInt16)) = true := by native_decide
theorem leaveG_size : leaveG.size ≤ 0x800 := by native_decide
theorem descent_tie : soundTie descent = true := by native_decide
theorem descent_flags : (gAt descent.G 0x1FD).sub (.set [0xA5]) = true := by native_decide
theorem descent_buffer : (List.range descent.rels.size).any (fun n => descent.rels[n]!.buf) = true := by native_decide

theorem buffers_far : bufCells.all (fun a => decide (a < 0x800) && decide (a ≠ 0x772) && decide (a ≠ 0x722)) = true := by native_decide

theorem tune_low {A : Area} {r : Ram} (tie : soundTie A = true) (m : A.Mem r) : (below 50).mem (r 0x7C7) = true := by
  obtain ⟨n, hn, t⟩ := List.any_eq_true.1 tie
  obtain ⟨row, hr, hc⟩ := (m.rel n (List.mem_range.1 hn)).1
  obtain ⟨q, hq, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 t row hr)
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  rw [← e.1]; exact VS.sub_sound e.2 (hc q hq)

theorem fits_entry {g : Global} {r : Plain} (pc : r.regs.pc = 0x8082) (sp : r.regs.s = 0xFC) (p : r.regs.p &&& 0x3C = 0x24) (i : r.regs.p &&& 4 ≠ 0)
    (bad : r.bad = false) (glob : ∀ a, (gAt g a).mem (r.ram a) = true) : Fits (entry g) r :=
  ⟨pc, sp, rfl, rfl, rfl, plain_regP p, i, bad, by simp [Node.view, Smb.Bound.Sweep.entry], glob, by simp⟩

theorem leaving_of {r : Ram} {c : Plan.Core} (e : Entry (Over r) c) (al : Aligned c) : Leaving c := by
  obtain ⟨z, m, ⟨y, hy, k⟩, ⟨c1, c2, same⟩, _⟩ := e.ram
  obtain rfl := List.mem_singleton.1 hy
  have at_ {a : UInt16} (n1 : a < 0x800) (n2 : a ≠ 0x772) (n3 : a ≠ 0x722) := same a n1 n2 n3
  have one {a : UInt16} {v : UInt8} (h : c.p.ram a = v) : (VS.set [v]).mem (c.p.ram a) = true := by rw [h]; simp [VS.mem]
  have k' {d : UInt16 × VS} (hd : d ∈ downCells) (n1 : d.1 < 0x800) (n2 : d.1 ≠ 0x772) (n3 : d.1 ≠ 0x722) : d.2.mem (c.p.ram d.1) = true := by
    rw [at_ n1 n2 n3]; exact k d hd
  have opened : ∀ d ∈ openCells, d.2.mem (c.p.ram d.1) = true := by
    intro d hd
    simp only [openCells, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one e.frame.saved.2.1
    · exact one e.frame.saved.2.2
    · exact k' (d := (0x340, .set [0])) (by simp [downCells]) (by decide) (by decide) (by decide)
    · exact one c2
    · exact k' (d := (0x752, .set [1])) (by simp [downCells]) (by decide) (by decide) (by decide)
    · exact one c1
    · exact k' (d := (0x773, .set [0])) (by simp [downCells]) (by decide) (by decide) (by decide)
    · exact k' (d := (0x776, .set [0, 0x80])) (by simp [downCells]) (by decide) (by decide) (by decide)
    · show (below 50).mem (c.p.ram 0x7C7) = true
      rw [at_ (by decide) (by decide) (by decide)]; exact tune_low descent_tie m
  have glob : ∀ a, (gAt leaveG a).mem (c.p.ram a) = true := by
    intro a
    by_cases ha : a < 0x800
    · have g := List.all_eq_true.1 leave_closed a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 ha))
      rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, Bool.or_eq_true, List.any_eq_true] at g
      by_cases hn : ∃ d ∈ openCells, (d.1 == a) = true
      · obtain ⟨d, hd, ha⟩ := hn
        obtain rfl := beq_iff_eq.1 ha
        exact VS.sub_sound (List.all_eq_true.1 leave_open d hd) (opened d hd)
      · have no {v : VS} (h : (a, v) ∈ openCells) : False := hn ⟨_, h, by simp⟩
        have n1 : a ≠ 0x772 := fun h => no (v := .set [0]) (by rw [h]; simp [openCells])
        have n2 : a ≠ 0x722 := fun h => no (v := .set [0]) (by rw [h]; simp [openCells])
        rw [at_ ha n1 n2]; exact VS.sub_sound (g.resolve_left hn) (m.glob a)
    · rw [gAt_out leaveG_size ha]; rfl
  have flags : c.p.regs.p &&& 0x3C = 0x24 := by
    have h5 : c.p.ram 0x1FD = 0xA5 := by
      rw [at_ (by decide) (by decide) (by decide)]; simpa [VS.mem] using VS.sub_sound descent_flags (m.glob 0x1FD)
    rw [e.flags, h5]; decide
  refine ⟨e.code, al, fits_entry e.pc e.sp flags e.i e.bad glob, ?_⟩
  obtain ⟨n, hn, hb⟩ := List.any_eq_true.1 descent_buffer
  refine committed_same (fun a ha => ?_) ((m.rel n (List.mem_range.1 hn)).2 hb)
  have b := List.all_eq_true.1 buffers_far a (bufCells_in ha)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at b
  exact at_ b.1.1 b.1.2 b.2

/-! ## The leg -/

/-- **The start of the descent**: `HandlePipeEntry` ran in the frame before. The state fits the area `descent`, and the count is new. -/
structure Sinking (c : Plan.Core) : Prop where
  entry : Entry descent.Between c
  count : c.p.ram 0x6DE = 0x30

/-- The cells of `untouched` are as in `r`. -/
def Untold (r : Ram) (c : Plan.Core) : Prop := ∀ i ∈ untouched, c.p.ram i = r i

/-- The state still fits the sets of `descent`, but for `$772` and `$722`. -/
def Within (c : Plan.Core) : Prop := ∀ a, a < 0x800 → a ≠ 0x772 → a ≠ 0x722 → (gAt descent.G a).mem (c.p.ram a) = true

/-- With `$6DE` frames to go. -/
structure Sinks (start : Nat) (r : Ram) (q : Nat) (c : Plan.Core) : Prop where
  entry : Entry descent.Between c
  some : 1 ≤ (c.p.ram 0x6DE).toNat
  most : (c.p.ram 0x6DE).toNat ≤ 48
  clock : start + (48 - (c.p.ram 0x6DE).toNat) ≤ q
  same : Untold r c

theorem descent_area (r : Ram) (T start : Nat) :
    Leg descent.spec T (fun q c => start ≤ q ∧ Sinking c ∧ Untold r c) fun q c => start + 48 ≤ q ∧ Leaving c ∧ Within c ∧ Untold r c := by
  have cases_ {q : Nat} {c : Plan.Core} (h : Sinks start r q c) : c.p.ram 0x6DE = 1 ∨ 2 ≤ c.p.ram 0x6DE := by
    have := h.some
    by_cases e : (c.p.ram 0x6DE).toNat = 1
    · exact .inl (UInt8.toNat_inj.1 e)
    · exact .inr (UInt8.le_iff_toNat_le.2 (show 2 ≤ (c.p.ram 0x6DE).toNat by omega))
  refine Leg.of_inv (Sinks start r) (fun q c ⟨h, s, z⟩ => ?_) (fun q c _ h => ?_) fun q c n c' _ h t _ => ?_
  · have e : (c.p.ram 0x6DE).toNat = 48 := by rw [s.count]; rfl
    exact ⟨s.entry, by omega, by omega, by omega, z⟩
  · rcases cases_ h with e | e
    · exact (last_run h.entry e).1
    · exact (going_run h.entry e).1
  · rcases cases_ h with e | e
    · obtain ⟨safe, run⟩ := last_run h.entry e
      obtain ⟨rfl, e'⟩ := run n c' t
      rcases e'.ram with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · refine .inl ?_
        have k : c'.p.ram 0x6DE = c.p.ram 0x6DE := r2.1 _ (by decide)
        exact ⟨{ e' with ram := r1 }, by rw [k]; exact h.some, by rw [k]; exact h.most, by rw [k]; have := h.clock; omega,
          fun i hi => (r2.1 i (by revert i; decide)).trans (h.same i hi)⟩
      · refine .inr ⟨?_, ?_, ?_⟩
        · have := h.clock
          have e1 : (c.p.ram 0x6DE).toNat = 1 := by rw [e]; rfl
          omega
        · refine leaving_of { e' with ram := r1 } (e'.aligned safe t (r2.trans ?_))
          simpa [VS.mem] using VS.sub_sound descent_flags (h.entry.ram.mem.glob 0x1FD)
        · obtain ⟨z, m, _, s, z1⟩ := r1
          exact ⟨fun a n1 n2 n3 => by rw [s.2.2 a n1 n2 n3]; exact m.glob a, fun i hi =>
            ((s.2.2 i (by revert i; decide) (by revert i; decide) (by revert i; decide)).trans (z1 i hi)).trans (h.same i hi)⟩
    · obtain ⟨safe, run⟩ := going_run h.entry e
      obtain ⟨rfl, e'⟩ := run n c' t
      obtain ⟨g1, g2⟩ := going_frame e'.ram.2
      have entry' : Entry descent.Between c' := { e' with ram := e'.ram.1 }
      have size : Untold r c' := fun i hi => (g2 i hi).trans (h.same i hi)
      refine .inl ?_
      rcases g1 with k | ⟨two, k⟩
      · exact ⟨entry', by rw [k]; exact h.some, by rw [k]; exact h.most, by rw [k]; have := h.clock; omega, size⟩
      · have two := UInt8.le_iff_toNat_le.1 two
        have e2 : (2 : UInt8).toNat = 2 := rfl
        have e1 : (1 : UInt8).toNat = 1 := rfl
        have k : (c'.p.ram 0x6DE).toNat = (c.p.ram 0x6DE).toNat - 1 := by
          rw [k, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by omega))]; rfl
        have := h.most
        have := h.clock
        exact ⟨entry', by omega, by omega, by omega, size⟩

/-- **The descent, with what it leaves alone**: his size and status and the digits of the game timer, and the sets of `descent`. -/
theorem descent_leg_with (r : Ram) (T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Sinking c ∧ Untold r c) fun q c => start + 48 ≤ q ∧ Leaving c ∧ Within c ∧ Untold r c :=
  descent_spec ▸ descent_area r T start

/-- **The descent, with his size and status.** -/
theorem descent_leg_as {v w : UInt8} (T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Sinking c ∧ Sized v w c) fun q c => start + 48 ≤ q ∧ Leaving c ∧ Sized v w c := by
  intro q₀ c₀ ⟨a, b, z⟩
  exact (descent_leg_with c₀.p.ram T start).mono (A' := fun q c => start ≤ q ∧ Sinking c ∧ Untold c₀.p.ram c) (fun _ _ h => h)
    (fun _ _ _ h => ⟨h.1, h.2.1, (h.2.2.2 _ (by decide)).trans z.1, (h.2.2.2 _ (by decide)).trans z.2⟩) q₀ c₀ ⟨a, b, fun _ _ => rfl⟩

/-- **The descent.** From the first handler entry with `$0E = 3`, every handler run is safe, whatever is pressed and however long
the game is paused, and the area is left after 48 charges at the earliest. -/
theorem descent_leg (T start : Nat) : Leg oneOne T (fun q c => start ≤ q ∧ Sinking c) fun q c => start + 48 ≤ q ∧ Leaving c := by
  intro q₀ c₀ a
  exact (descent_leg_as T start).mono (A' := fun q c => start ≤ q ∧ Sinking c ∧ Sized _ _ c) (fun _ _ h => h)
    (fun _ _ _ h => ⟨h.1, h.2.1⟩) q₀ c₀ ⟨a.1, a.2, rfl, rfl⟩

#print axioms descent_leg_with
#print axioms descent_leg_as
#print axioms descent_leg
end Smb.Level.Room
