import Smb.Level.Room.SideTail
import Smb.Level.Room.Descent
import Smb.Level.Room.Exiting
import Smb.Level.Play.Clock

/-!
# Into the side pipe of the bonus room

From the first handler entry with `$0E = 2` (`Siding`) to the end of the side walk (`Exiting`), at least 160 charges later. Every handler
run on the way is safe and 1-1 is not left. The game may be paused for as long as the player likes; enemies go on.

A frame that is not paused takes 1 off the count `$6DE`, and the one in which it gets to 0 is the last (`$B20B` to `$B21B`). If Mario touches
the pipe with the low four bits of his x position 0, the count starts at 0, and the walk takes 256 frames.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

theorem aside_routine : ∀ i, i < aside.ext.size → ProcSpec aside.spec V aside.rels aside.G aside.Base aside.ext[i]! :=
  fun i hi => absurd hi (by rw [aside_ext]; omega)

/-! ## A frame that is not the last -/

theorem side_kinds {st : Cells} (head : aside.tripOk sideHints (some (0xAEF6, lastGoing)) none walking (cuts2 sideHead) [gateBox st] [] = true)
    (within : (walking.cells ++ st.map (·.1)).all walking.held.contains = true) :
    aside.Kinds walking.held st (0xAEF6, lastGoing) walking sideHead walking [] where
  start := aside_start
  gate := ⟨_, aside_gate⟩
  head := ⟨_, head⟩
  tail := ⟨_, aside_tail⟩
  within := within
  ext := aside_routine
  low := aside_low

/-- His size and status and the digits of the game timer. -/
def steadies : List UInt16 := [0x754, 0x756, 0x7F8, 0x7F9, 0x7FA]

/-- What a frame that is not the last does: nothing, if the game is paused, or the count goes down by 1. The game timer does not run. -/
theorem side_frame {r r' : Ram} (h : Halves lastGoing walking (effs2 sideHead) walking (effs2 ([] : List (Station aside))) r r') :
    (r' 0x6DE = r 0x6DE ∨ r 0x6DE ≠ 1 ∧ r' 0x6DE = r 0x6DE - 1) ∧ ∀ i ∈ steadies, r' i = r i := by
  rcases h with t | ⟨s, _, t1, t2⟩
  · have s := paused (es := effs2 (sideHead.drop 2)) t (by decide)
    exact ⟨.inl (s.1 _ (by decide)), fun i hi => s.1 i (by revert i; decide)⟩
  · obtain ⟨a0, a, h1, h2, t⟩ := Trip.must t1
    have h2 : a = a0 := h2
    subst h2
    obtain ⟨c0, c, h3, h4, t⟩ := t.goes
    have h4 : c = c0 := h4
    subst h4
    obtain ⟨y, z, g1, ⟨g2, g3, g4⟩, _, g5⟩ := Trip.must t
    obtain ⟨_, h5⟩ : _ ∧ walking.Still s r' := t2
    have h := (h1.trans h3).trans g1
    have k {i : UInt16} (hi : i ∈ walking.held) : y i = r i := h.1 i hi
    have l {i : UInt16} (hi : i ∈ walking.held) : r' i = z i := (h5.1 i hi).trans (g5.1 i hi)
    rw [k (by decide)] at g2 g3
    refine ⟨.inr ⟨g2, (l (by decide)).trans g3⟩, fun i hi => ?_⟩
    have w : i ∈ walking.held := by revert i; decide
    exact (l w).trans ((g4 _ (by revert i; decide)).trans (k w))

theorem low_or_high {u : UInt8} (h : u ≠ 1) : (VS.set ((List.range 0x9F).map fun i => (i + 2).toUInt8)).mem u = true ∨
    (VS.set (0 :: (List.range 0x80).map fun i => (i + 0x80).toUInt8)).mem u = true := by
  have k : (allBytes.all fun u => u == 1 || (VS.set ((List.range 0x9F).map fun i => (i + 2).toUInt8)).mem u ||
      (VS.set (0 :: (List.range 0x80).map fun i => (i + 0x80).toUInt8)).mem u) = true := by native_decide
  have := List.all_eq_true.1 k u (Smb.Abs.mem_allBytes u)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  exact this.elim (fun x => .inl (x.resolve_left h)) .inr

theorem side_run {c : Plan.Core} (e : Entry aside.Between c) (more : c.p.ram 0x6DE ≠ 1) :
    Safe aside.spec c ∧ ∀ n c', Tick aside.spec c n c' → n = 1 ∧
      Entry (fun r => aside.Between r ∧ Halves lastGoing walking (effs2 sideHead) walking (effs2 ([] : List (Station aside))) c.p.ram r) c' := by
  have need : ∀ j ∈ sideHead, ∀ r, j.2.1.need r := fun j hj r => by
    simp only [sideHead, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> exact True.intro
  rcases low_or_high more with k | k
  · refine (side_kinds (st := stLow) aside_headLow (by native_decide)).route e (fun d hd => ?_) (Needs2.trivial need _) fun s _ _ t => ?_
    · rw [List.mem_singleton.1 hd]; exact k
    · exact Needs2.trivial (fun _ h => absurd h List.not_mem_nil) _
  · refine (side_kinds (st := stHigh) aside_headHigh (by native_decide)).route e (fun d hd => ?_) (Needs2.trivial need _) fun s _ _ t => ?_
    · rw [List.mem_singleton.1 hd]; exact k
    · exact Needs2.trivial (fun _ h => absurd h List.not_mem_nil) _

/-! ## The last frame -/

/-- What the last frame leaves: a state `z` of the area at `$B218`, but for `$772` and `$722`, which are 0. -/
def Shut (r r' : Ram) : Prop := ∃ z, aside.Mem z ∧ Knows sideDown z ∧ Closed z r' ∧ ∀ i ∈ steadies, z i = r i

def Waits (r r' : Ram) : Prop := aside.Mem r' ∧ (r' 0x340 = 0 ∨ r' 0x773 = 6) ∧ walking.Still r r'

theorem sideLast_free : ∀ j ∈ sideLast, ∀ r, j.2.1.need r := fun j hj r => by
  simp only [sideLast, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> exact True.intro

theorem sideLast_head {r z : Ram} (t : Trip false true walking (effs2 sideLast) r z) : ∀ i ∈ steadies, z i = r i := by
  obtain ⟨a0, a, h1, h2, t⟩ := Trip.must t
  have h2 : a = a0 := h2
  subst h2
  obtain ⟨c0, c, h3, h4, t⟩ := t.goes
  have h4 : c = c0 := h4
  subst h4
  have h := h1.trans h3
  obtain ⟨_, t⟩ : _ ∧ shutting.Still c z := t
  exact fun i hi => (t.1 i hi).trans (h.1 i (by revert i; decide))

theorem sideLast_body {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (one : c.p.ram 0x6DE = 1) (mm : aside.Mem c.p.ram) :
    Thru aside.spec [] c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧
      (Waits c.p.ram c'.p.ram ∨ Shut c.p.ram c'.p.ram) := by
  have hl := aside_limits
  have ext := aside_routine
  refine (Area.start aside_start h hf h2 mm).bind fun c1 R => ?_
  have w1 {a : UInt16} (ha : a ∈ walking.held) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have f1 : aside.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) hl ext _ _ _ _ aside_gate (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f2⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  have w2 {a : UInt16} (ha : a ∈ walking.held) : c2.p.ram a = c.p.ram a := (t.2.1 a ha).trans (w1 ha)
  have s2 : ∀ a ∈ saved, c2.p.ram a = c.p.ram a := fun a ha => (same a ha).trans (R.same a (List.mem_append_left _ ha))
  have still : walking.Still c.p.ram c2.p.ram := ⟨fun a ha => w2 ha, fun _ h => absurd h List.not_mem_nil⟩
  have f2' : aside.Fit (gateBox stLastGo) c2 := by
    refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
    rcases List.mem_append.1 (mem_sorted hd) with hd | hd
    · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
    · rw [List.mem_singleton.1 hd]
      show (VS.set [1]).mem (c2.p.ram 0x6DE) = true
      rw [w2 (by decide), one]; rfl
  refine (Thru.drop (Area.trip hl ext _ _ _ _ _ aside_lastHead (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f2' (Needs2.trivial sideLast_free _))).bind fun c3 T => ?_
  replace T := T.after s2 still
  cases T with
  | done a b d e s t => exact Thru.here a.bad (d.quiet hl) ⟨a, b, s, .inl ⟨d, e, paused (es := effs2 (sideLast.drop 2)) t (by decide)⟩⟩
  | fit l e box s t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f3⟩ := box
  have kn : Knows sideDown c3.p.ram := ⟨y, hy, f3.hold.cells⟩
  have ctrl : c3.p.ram 0x778 < 0x80 := by
    have := (small_mem (n := 0x80) (by decide)).1 (VS.sub_sound aside_low (f3.mem.glob 0x778))
    exact UInt8.lt_iff_toNat_lt.2 this
  have late : ∀ a, (gAt (lateG aside.world aside.level aside.ev) a).mem (c3.p.ram a) = true := by
    intro a
    by_cases ha : a < 0x800
    · have := List.all_eq_true.1 aside_late a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 ha))
      rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at this
      exact VS.sub_sound this (f3.mem.glob a)
    · rw [gAt_out (lateG_facts _ _ _).2.2.1 ha]; rfl
  have hh := f3.hold
  have hold : Holds (fun _ => true) (lateG aside.world aside.level aside.ev) c3.p.ram y c3.p :=
    ⟨hh.pc, hh.sp, hh.a, hh.x, hh.y, hh.p, hh.i, hh.bad, hh.cells, late, fun _ _ => rfl⟩
  refine (Thru.drop (down (List.all_eq_true.1 aside_down y hy) f3.code f3.ctrl hold ctrl)).mono ?_
  rintro c4 ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun a ha => ?_, .inr ⟨_, f3.mem, kn, h3, sideLast_head t⟩⟩
  exact (h3.2.2 a (by revert a; decide) (by revert a; decide) (by revert a; decide)).trans (s a ha)

theorem sideLast_run {c : Plan.Core} (he : Entry aside.Between c) (one : c.p.ram 0x6DE = 1) :
    Safe aside.spec c ∧ ∀ n c', Tick aside.spec c n c' → n = 1 ∧
      Entry (fun r => (aside.Between r ∧ walking.Still c.p.ram r) ∨ (Shut c.p.ram r ∧ r 0x1FD = c.p.ram 0x1FD)) c' := by
  have quiet : aside.spec.out c.p.ram = false := he.ram.mem.quiet aside_limits
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
  subst ht
  have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (fun _ _ => rfl) trivial
  have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
  have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
  have body := sideLast_body (c := (Mach.run 5 t).core) head.here q5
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
    · refine UInt8.lt_iff_toNat_lt.2 ((small_mem (n := 0x80) (by decide)).1 (VS.sub_sound aside_low ?_))
      rcases d with ⟨d1, _⟩ | ⟨z, d1, _, d3, _⟩
      · exact d1.glob 0x778
      · rw [d3.2.2 0x778 (by decide) (by decide) (by decide)]; exact d1.glob 0x778

/-! ## The end -/

/-- The cells of `exitG` that the area's sets do not give. -/
def doneCells : Cells := [(0x1FE, .set [0x57]), (0x1FF, .set [0x80]), (0x340, .set [0]), (0x722, .set [0]), (0x752, .set [2]), (0x772, .set [0]),
  (0x773, .set [0]), (0x776, .set [0, 0x80]), (0x7C7, below 50)]

/-- What `sideDown` says. -/
def shutCells : Cells := [(0x1F8, .set [0xF5]), (0x1F9, .set [0xAE]), (0x1FA, .set [0x77]),
  (0x1FB, .set [0x81]), (0x340, .set [0]), (0x752, .set [2]), (0x773, .set [0]), (0x776, .set [0, 0x80])]

theorem exit_open : doneCells.all (fun d => d.2.sub (gAt exitG d.1)) = true := by native_decide
theorem exit_closed : (List.range 0x800).all (fun n => doneCells.any (·.1 == n.toUInt16) ||
    (gAt aside.G n.toUInt16).sub (gAt exitG n.toUInt16)) = true := by native_decide
theorem aside_tie : soundTie aside = true := by native_decide
theorem aside_flags : (gAt aside.G 0x1FD).sub (.set [0xA5]) = true := by native_decide
theorem aside_buffer : (List.range aside.rels.size).any (fun n => aside.rels[n]!.buf) = true := by native_decide

theorem exiting_of {r : Ram} {c : Plan.Core} (e : Entry (Shut r) c) (al : Aligned c) : Exiting c := by
  obtain ⟨z, m, ⟨y, hy, k⟩, ⟨c1, c2, same⟩, _⟩ := e.ram
  obtain rfl := List.mem_singleton.1 hy
  have at_ {a : UInt16} (n1 : a < 0x800) (n2 : a ≠ 0x772) (n3 : a ≠ 0x722) := same a n1 n2 n3
  have one {a : UInt16} {v : UInt8} (h : c.p.ram a = v) : (VS.set [v]).mem (c.p.ram a) = true := by rw [h]; simp [VS.mem]
  have k' {d : UInt16 × VS} (hd : d ∈ shutCells) (n1 : d.1 < 0x800) (n2 : d.1 ≠ 0x772) (n3 : d.1 ≠ 0x722) : d.2.mem (c.p.ram d.1) = true := by
    rw [at_ n1 n2 n3]; exact k d hd
  have opened : ∀ d ∈ doneCells, d.2.mem (c.p.ram d.1) = true := by
    intro d hd
    simp only [doneCells, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one e.frame.saved.2.1
    · exact one e.frame.saved.2.2
    · exact k' (d := (0x340, .set [0])) (by simp [shutCells]) (by decide) (by decide) (by decide)
    · exact one c2
    · exact k' (d := (0x752, .set [2])) (by simp [shutCells]) (by decide) (by decide) (by decide)
    · exact one c1
    · exact k' (d := (0x773, .set [0])) (by simp [shutCells]) (by decide) (by decide) (by decide)
    · exact k' (d := (0x776, .set [0, 0x80])) (by simp [shutCells]) (by decide) (by decide) (by decide)
    · show (below 50).mem (c.p.ram 0x7C7) = true
      rw [at_ (by decide) (by decide) (by decide)]; exact tune_low aside_tie m
  have glob : ∀ a, (gAt exitG a).mem (c.p.ram a) = true := by
    intro a
    by_cases ha : a < 0x800
    · have g := List.all_eq_true.1 exit_closed a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 ha))
      rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, Bool.or_eq_true, List.any_eq_true] at g
      by_cases hn : ∃ d ∈ doneCells, (d.1 == a) = true
      · obtain ⟨d, hd, ha⟩ := hn
        obtain rfl := beq_iff_eq.1 ha
        exact VS.sub_sound (List.all_eq_true.1 exit_open d hd) (opened d hd)
      · have no {v : VS} (h : (a, v) ∈ doneCells) : False := hn ⟨_, h, by simp⟩
        have n1 : a ≠ 0x772 := fun h => no (v := .set [0]) (by rw [h]; simp [doneCells])
        have n2 : a ≠ 0x722 := fun h => no (v := .set [0]) (by rw [h]; simp [doneCells])
        rw [at_ ha n1 n2]; exact VS.sub_sound (g.resolve_left hn) (m.glob a)
    · rw [gAt_out exitG_size ha]; rfl
  have flags : c.p.regs.p &&& 0x3C = 0x24 := by
    have h5 : c.p.ram 0x1FD = 0xA5 := by
      rw [at_ (by decide) (by decide) (by decide)]; simpa [VS.mem] using VS.sub_sound aside_flags (m.glob 0x1FD)
    rw [e.flags, h5]; decide
  refine ⟨e.code, al, fits_entry e.pc e.sp flags e.i e.bad glob, ?_⟩
  obtain ⟨n, hn, hb⟩ := List.any_eq_true.1 aside_buffer
  refine committed_same (fun a ha => ?_) ((m.rel n (List.mem_range.1 hn)).2 hb)
  have b := List.all_eq_true.1 buffers_far a (bufCells_in ha)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at b
  exact at_ b.1.1 b.1.2 b.2

/-! ## The leg -/

/-- **Mario starts into the side pipe**: `$0E = 2`, and the count has just been set. The state fits the area `aside`; `Siding.of_room` gives it
from play in the room. -/
structure Siding (c : Plan.Core) : Prop where
  entry : Entry aside.Between c
  count : c.p.ram 0x6DE = 0xA0 ∨ c.p.ram 0x6DE = 0

/-- The frames that the count `u` stands for. -/
def frames (u : UInt8) : Nat := if u = 0 then 256 else u.toNat

theorem frames_one : frames 1 = 1 := by decide
theorem frames_pos (u : UInt8) : 1 ≤ frames u := by
  unfold frames; split
  · omega
  · rename_i h
    have : u.toNat ≠ 0 := fun e => h (UInt8.toNat_inj.1 e)
    omega
theorem frames_less {u : UInt8} (h : u ≠ 1) : frames (u - 1) + 1 = frames u := by
  have k : (allBytes.all fun u => u == 1 || decide (frames (u - 1) + 1 = frames u)) = true := by native_decide
  have := List.all_eq_true.1 k u (Smb.Abs.mem_allBytes u)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact this.resolve_left h

/-- On the way, to be over `goal` charges in. -/
structure Sides (goal : Nat) (v w : UInt8) (k : Nat) (q : Nat) (c : Plan.Core) : Prop where
  entry : Entry aside.Between c
  clock : goal ≤ q + frames (c.p.ram 0x6DE)
  sized : Sized v w c
  units : Play.count c.p.ram = k

theorem steady_sized {v w : UInt8} {k : Nat} {c c' : Plan.Core} (h : ∀ i ∈ steadies, c'.p.ram i = c.p.ram i) (z : Sized v w c)
    (u : Play.count c.p.ram = k) : Sized v w c' ∧ Play.count c'.p.ram = k :=
  ⟨⟨(h _ (by decide)).trans z.1, (h _ (by decide)).trans z.2⟩, (count_eq ⟨h _ (by decide), h _ (by decide), h _ (by decide)⟩).trans u⟩

theorem side_area {v w : UInt8} (T start k : Nat) :
    Leg aside.spec T (fun q c => start ≤ q ∧ Siding c ∧ Sized v w c ∧ Play.count c.p.ram = k)
      fun q c => start + 160 ≤ q ∧ Exiting c ∧ Sized v w c ∧ Play.count c.p.ram = k := by
  refine Leg.of_inv (Sides (start + 160) v w k) (fun q c ⟨h, s, z, u⟩ => ⟨s.entry, ?_, z, u⟩) (fun q c _ h => ?_) fun q c n c' _ h t _ => ?_
  · rcases s.count with e | e <;> rw [e]
    · have : frames 0xA0 = 160 := by decide
      omega
    · have : frames 0 = 256 := by decide
      omega
  · by_cases e : c.p.ram 0x6DE = 1
    · exact (sideLast_run h.entry e).1
    · exact (side_run h.entry e).1
  · by_cases e : c.p.ram 0x6DE = 1
    · obtain ⟨safe, run⟩ := sideLast_run h.entry e
      obtain ⟨rfl, e'⟩ := run n c' t
      rcases e'.ram with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · obtain ⟨z, u⟩ := steady_sized (c' := c') (fun i hi => r2.1 i (by revert i; decide)) h.sized h.units
        refine .inl ⟨{ e' with ram := r1 }, ?_, z, u⟩
        rw [r2.1 0x6DE (by decide)]; have := h.clock; omega
      · refine .inr ⟨?_, ?_, ?_⟩
        · have := h.clock
          rw [e, frames_one] at this
          exact this
        · refine exiting_of { e' with ram := r1 } (e'.aligned safe t (r2.trans ?_))
          simpa [VS.mem] using VS.sub_sound aside_flags (h.entry.ram.mem.glob 0x1FD)
        · obtain ⟨z, _, _, s, z1⟩ := r1
          exact steady_sized (c' := c') (fun i hi => (s.2.2 i (by revert i; decide) (by revert i; decide) (by revert i; decide)).trans (z1 i hi)) h.sized h.units
    · obtain ⟨safe, run⟩ := side_run h.entry e
      obtain ⟨rfl, e'⟩ := run n c' t
      obtain ⟨g1, g2⟩ := side_frame e'.ram.2
      obtain ⟨z, u⟩ := steady_sized (c' := c') g2 h.sized h.units
      refine .inl ⟨{ e' with ram := e'.ram.1 }, ?_, z, u⟩
      have := h.clock
      rcases g1 with k | ⟨more, k⟩
      · rw [k]; omega
      · rw [k]; have := frames_less more; omega

/-- **The side walk, with the game timer's count**, which does not change. -/
theorem side_count_as {v w : UInt8} (T start k : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Siding c ∧ Sized v w c ∧ Play.count c.p.ram = k)
      fun q c => start + 160 ≤ q ∧ Exiting c ∧ Sized v w c ∧ Play.count c.p.ram = k :=
  aside_spec ▸ side_area T start k

theorem side_leg_as {v w : UInt8} (T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Siding c ∧ Sized v w c) fun q c => start + 160 ≤ q ∧ Exiting c ∧ Sized v w c := by
  intro q₀ c₀ a
  exact (side_count_as T start (Play.count c₀.p.ram)).mono (A' := fun q c => start ≤ q ∧ Siding c ∧ Sized v w c ∧ Play.count c.p.ram = _)
    (fun _ _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) q₀ c₀ ⟨a.1, a.2.1, a.2.2, rfl⟩

private theorem side_sizes : ((gAt aside.G 0x754).sub (below 2) && (gAt aside.G 0x756).sub (below 3)) = true := by native_decide

theorem Siding.sizes {c : Plan.Core} (h : Siding c) : c.p.ram 0x754 < 2 ∧ c.p.ram 0x756 < 3 := by
  have s := Bool.and_eq_true_iff.1 side_sizes
  exact ⟨UInt8.lt_iff_toNat_lt.2 (below_lt (VS.sub_sound s.1 (h.entry.ram.mem.glob _)) (by decide)),
    UInt8.lt_iff_toNat_lt.2 (below_lt (VS.sub_sound s.2 (h.entry.ram.mem.glob _)) (by decide))⟩

#print axioms side_count_as
#print axioms side_leg_as
end Smb.Level.Room
