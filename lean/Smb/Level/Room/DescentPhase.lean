import Smb.Level.Room.PhaseTail
import Smb.Level.Room.Descent
import Smb.Level.Phase

/-!
# The phase `$77F` on the way down the bonus pipe

As `Descent`, with `$747 = 0` at the start. A frame is paused and leaves `$77F` and the count `$6DE` alone, or it moves `$77F` and
takes 1 off the count. So at least 48 runs move `$77F` before the descent is over (`descent_phased`).
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

theorem phaseTick_down {u : UInt8} (h : u ≤ 0x14) : phaseTick u = phaseDown u := by
  unfold phaseTick phaseDown
  by_cases z : u = 0
  · subst z; decide
  · rw [if_neg z, if_pos]
    bv_decide

/-! ## A frame that is not the last -/

theorem timing_kinds : descent.Kinds timing.held (stGoing ++ notFrozen) (0xAEF6, lastGoing) timing timingHead timing timingTail where
  start := timing_start
  gate := ⟨_, timing_gate⟩
  head := ⟨_, timing_head⟩
  tail := ⟨_, timing_tail⟩
  within := by native_decide
  ext := Area.routine descent_loader
  low := descent_low

/-- What the frames leave alone, but for the count and `$77F`. -/
def phaseCalm : List UInt16 := 0x747 :: 0x753 :: untouched

/-- Up to the gate and past the timers. -/
theorem timing_gone {m : Follow} {es : List (Smb.Level.Play.Kind × (Ram → Ram → Prop) × Follow)} {r s : Ram}
    (t : Trip false true timing ((.must, fun r r' => r' = r, timing) :: (.gate, Phasing, m) :: (.must, fun r r' => r' = r, m) :: es) r s) :
    ∃ c, c 0x77F = phaseTick (r 0x77F) ∧ (∀ i ∈ 0x6DE :: phaseCalm, c i = r i) ∧
      ∃ b, m.Still c b ∧ Trip false true m es b s := by
  obtain ⟨a0, a, h1, h2, t⟩ := Trip.must t
  have h2 : a = a0 := h2
  subst h2
  obtain ⟨c0, c, h3, ⟨h4, h5⟩, t⟩ := t.goes
  obtain ⟨b0, b, h6, h7, t⟩ := Trip.must t
  have h7 : b = b0 := h7
  subst h7
  have h := h1.trans h3
  refine ⟨c, ?_, fun i hi => ?_, _, h6, t⟩
  · rw [h4, h.1 0x77F (by decide)]
  · exact (h5 i (by revert i; decide) (by revert i; decide)).trans (h.1 i (by revert i; decide))

theorem timing_going {r s : Ram} (t : Trip false true timing (effs2 timingHead) r s) :
    2 ≤ r 0x6DE ∧ s 0x6DE = r 0x6DE - 1 ∧ s 0x77F = phaseTick (r 0x77F) ∧ ∀ i ∈ phaseCalm, s i = r i := by
  obtain ⟨c, p, k, b, st, t⟩ := timing_gone t
  have k {i : UInt16} (hi : i ∈ 0x6DE :: phaseCalm) : b i = r i := (st.1 i (by revert i; decide)).trans (k i hi)
  have p : b 0x77F = phaseTick (r 0x77F) := (st.1 _ (by decide)).trans p
  have fin {x : Ram} (e : ∀ i ∈ 0x6DE :: phaseCalm, x i = r i) (p : x 0x77F = phaseTick (r 0x77F)) (t : Trip false true timing [(.must, CountDown, timing)] x s) :
      2 ≤ r 0x6DE ∧ s 0x6DE = r 0x6DE - 1 ∧ s 0x77F = phaseTick (r 0x77F) ∧ ∀ i ∈ phaseCalm, s i = r i := by
    obtain ⟨y, z, g1, ⟨g2, g3, g4⟩, _, g5⟩ := Trip.must t
    have k {i : UInt16} (hi : i ∈ 0x6DE :: phaseCalm) : y i = r i := (g1.1 i (by revert i; decide)).trans (e i hi)
    rw [k (by simp)] at g2 g3
    exact ⟨g2, (g5.1 _ (by decide)).trans g3, (g5.1 _ (by decide)).trans ((g4 _ (by decide)).trans ((g1.1 _ (by decide)).trans p)),
      fun i hi => (g5.1 i (by revert i; decide)).trans ((g4 _ (by revert i; decide)).trans (k (List.mem_cons_of_mem _ hi)))⟩
  rcases Trip.opt t with t | ⟨x, y, g1, g2, t⟩
  · exact fin (fun _ => k) p t
  · refine fin (fun i hi => ?_) ?_ t
    · exact (others g2 (by revert i; decide)).trans ((g1.1 i (by revert i; decide)).trans (k hi))
    · exact (others g2 (by decide)).trans ((g1.1 _ (by decide)).trans p)

/-- What a frame that is not the last does: nothing, if the game is paused, or the count goes down by 1 and `$77F` moves. -/
theorem timing_frame {r r' : Ram} (h : Halves lastGoing timing (effs2 timingHead) timing (effs2 timingTail) r r') :
    ((r' 0x6DE = r 0x6DE ∧ r' 0x77F = r 0x77F) ∨ 2 ≤ r 0x6DE ∧ r' 0x6DE = r 0x6DE - 1 ∧ r' 0x77F = phaseTick (r 0x77F)) ∧ ∀ i ∈ phaseCalm, r' i = r i := by
  rcases h with t | ⟨s, _, t1, t2⟩
  · have s := paused (es := effs2 (timingHead.drop 2)) t (by decide)
    exact ⟨.inl ⟨s.1 _ (by decide), s.1 _ (by decide)⟩, fun i hi => s.1 i (by revert i; decide)⟩
  · obtain ⟨g1, g2, g3, g4⟩ := timing_going t1
    obtain ⟨x, y, h1, ⟨_, h3⟩, _, h4⟩ := Trip.must t2
    have k {i : UInt16} (hi : i ∈ 0x6DE :: untouched ++ clockTwo) : r' i = s i :=
      (h4.1 i (by revert i; decide)).trans ((h3 i hi).trans (h1.1 i (by revert i; decide)))
    exact ⟨.inr ⟨g1, (k (by decide)).trans g2, (k (by decide)).trans g3⟩, fun i hi => (k (by revert i; decide)).trans (g4 i hi)⟩

theorem timing_run {c : Plan.Core} (e : Entry descent.Between c) (two : 2 ≤ c.p.ram 0x6DE) (free : c.p.ram 0x747 = 0) :
    Safe descent.spec c ∧ ∀ n c', Tick descent.spec c n c' → n = 1 ∧
      Entry (fun r => descent.Between r ∧ Halves lastGoing timing (effs2 timingHead) timing (effs2 timingTail) c.p.ram r) c' := by
  refine timing_kinds.route e (fun d hd => ?_) (Needs2.trivial (fun j hj r => ?_) _) fun s _ _ t => ?_
  · rcases List.mem_append.1 hd with hd | hd
    · rw [List.mem_singleton.1 hd]
      have k := (small_mem (n := 0x31) (by decide)).1 (VS.sub_sound descent_counts (e.ram.mem.glob 0x6DE))
      have := UInt8.le_iff_toNat_le.1 two
      have e2 : (2 : UInt8).toNat = 2 := rfl
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
      refine ⟨(c.p.ram 0x6DE).toNat - 2, by omega, ?_⟩
      rw [show (c.p.ram 0x6DE).toNat - 2 + 2 = (c.p.ram 0x6DE).toNat by omega]; exact UInt8.ofNat_toNat
    · rw [List.mem_singleton.1 hd]; simp [VS.mem, free]
  · simp only [timingHead, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact True.intro
  · exact ⟨fun h => (by cases h), fun x h => ⟨True.intro, fun _ _ => True.intro⟩⟩

/-! ## The last frame -/

/-- What the last frame leaves if it is not paused: as `Over`, and `$77F` has moved. -/
def OverTicked (r r' : Ram) : Prop := ∃ z, descent.Mem z ∧ Knows lastDown z ∧ Closed z r' ∧ z 0x77F = phaseTick (r 0x77F) ∧ ∀ i ∈ phaseCalm, z i = r i

def StaysTimed (r r' : Ram) : Prop := descent.Mem r' ∧ (r' 0x340 = 0 ∨ r' 0x773 = 6) ∧ timing.Still r r'

theorem timingLast_free : ∀ j ∈ timingLastHead, ∀ r, j.2.1.need r := fun j hj r => by
  simp only [timingLastHead, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl <;> exact True.intro

theorem timing_closing {r z : Ram} (t : Trip false true timing (effs2 timingLastHead) r z) : z 0x77F = phaseTick (r 0x77F) ∧ ∀ i ∈ phaseCalm, z i = r i := by
  obtain ⟨c, p, k, b, st, t⟩ := timing_gone t
  have k {i : UInt16} (hi : i ∈ phaseCalm) : b i = r i := (st.1 i (by revert i; decide)).trans (k i (List.mem_cons_of_mem _ hi))
  have p : b 0x77F = phaseTick (r 0x77F) := (st.1 _ (by decide)).trans p
  rcases Trip.opt t with ⟨_, t⟩ | ⟨x, y, g1, g2, _, t⟩
  · exact ⟨(t.1 _ (by decide)).trans p, fun i hi => (t.1 i (by revert i; decide)).trans (k hi)⟩
  · exact ⟨(t.1 _ (by decide)).trans ((others g2 (by decide)).trans ((g1.1 _ (by decide)).trans p)),
      fun i hi => (t.1 i (by revert i; decide)).trans ((others g2 (by revert i; decide)).trans ((g1.1 i (by revert i; decide)).trans (k hi)))⟩

theorem timing_last_body {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (one : c.p.ram 0x6DE = 1) (free : c.p.ram 0x747 = 0) (mm : descent.Mem c.p.ram) :
    Thru descent.spec [] c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧
      (StaysTimed c.p.ram c'.p.ram ∨ OverTicked c.p.ram c'.p.ram) := by
  have hl := descent_limits
  have ext := Area.routine descent_loader
  refine (Area.start timing_start h hf h2 mm).bind fun c1 R => ?_
  have w1 {a : UInt16} (ha : a ∈ timing.held) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have f1 : descent.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) hl ext _ _ _ _ timing_gate (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f2⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  have w2 {a : UInt16} (ha : a ∈ timing.held) : c2.p.ram a = c.p.ram a := (t.2.1 a ha).trans (w1 ha)
  have s2 : ∀ a ∈ saved, c2.p.ram a = c.p.ram a := fun a ha => (same a ha).trans (R.same a (List.mem_append_left _ ha))
  have still : timing.Still c.p.ram c2.p.ram := ⟨fun a ha => w2 ha, fun _ h => absurd h List.not_mem_nil⟩
  have f2' : descent.Fit (gateBox (stLastGo ++ notFrozen)) c2 := by
    refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
    rcases List.mem_append.1 (mem_sorted hd) with hd | hd
    · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
    · rcases List.mem_append.1 hd with hd | hd
      · rw [List.mem_singleton.1 hd]
        show (VS.set [1]).mem (c2.p.ram 0x6DE) = true
        rw [w2 (by decide), one]; rfl
      · rw [List.mem_singleton.1 hd]
        show (VS.set [0]).mem (c2.p.ram 0x747) = true
        rw [w2 (by decide), free]; rfl
  refine (Thru.drop (Area.trip hl ext _ _ _ _ _ timing_lastHead (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f2' (Needs2.trivial timingLast_free _))).bind fun c3 T => ?_
  replace T := T.after s2 still
  cases T with
  | done a b d e s t => exact Thru.here a.bad (d.quiet hl) ⟨a, b, s, .inl ⟨d, e, paused (es := effs2 (timingLastHead.drop 2)) t (by decide)⟩⟩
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
  refine ⟨h1, h2, fun a ha => ?_, .inr ⟨_, f3.mem, kn, h3, timing_closing t⟩⟩
  exact (h3.2.2 a (by revert a; decide) (by revert a; decide) (by revert a; decide)).trans (s a ha)

theorem timing_last {c : Plan.Core} (he : Entry descent.Between c) (one : c.p.ram 0x6DE = 1) (free : c.p.ram 0x747 = 0) :
    Safe descent.spec c ∧ ∀ n c', Tick descent.spec c n c' → n = 1 ∧
      Entry (fun r => (descent.Between r ∧ timing.Still c.p.ram r) ∨ (OverTicked c.p.ram r ∧ r 0x1FD = c.p.ram 0x1FD)) c' := by
  have quiet : descent.spec.out c.p.ram = false := he.ram.mem.quiet descent_limits
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
  subst ht
  have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (fun _ _ => rfl) trivial
  have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
  have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
  have body := timing_last_body (c := (Mach.run 5 t).core) head.here q5
    (by rw [ram5]; exact he.ram.two) (by rw [ram5]; exact one) (by rw [ram5]; exact free) (by rw [ram5]; exact he.ram.mem)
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

/-! ## The leg -/

/-- `Sinks`, not frozen, and with at least as many moves of `$77F` left as the count says. -/
structure SinksPhased (start : Nat) (r : Ram) (u : UInt8) (P : Prop) (N E : Nat) (q : Nat) (c : Plan.Core) : Prop extends Sinks start r q c where
  free : c.p.ram 0x747 = 0
  turn : c.p.ram 0x753 = u
  phase : P → ∃ M, N + 48 ≤ M + (c.p.ram 0x6DE).toNat ∧ Phased M E q c.p.ram

theorem descent_area_turn (r : Ram) (u : UInt8) (P : Prop) (N E T start : Nat) :
    Leg descent.spec T (fun q c => start ≤ q ∧ Sinking c ∧ Untold r c ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x753 = u ∧ (P → Phased N E q c.p.ram))
      fun q c => start + 48 ≤ q ∧ Leaving c ∧ Within c ∧ Untold r c ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x753 = u ∧ (P → Phased (N + 48) E q c.p.ram) := by
  have cases_ {q : Nat} {c : Plan.Core} (h : SinksPhased start r u P N E q c) : c.p.ram 0x6DE = 1 ∨ 2 ≤ c.p.ram 0x6DE := by
    have := h.some
    by_cases e : (c.p.ram 0x6DE).toNat = 1
    · exact .inl (UInt8.toNat_inj.1 e)
    · exact .inr (UInt8.le_iff_toNat_le.2 (show 2 ≤ (c.p.ram 0x6DE).toNat by omega))
  have sub {i : UInt16} (hi : i ∈ untouched) : i ∈ phaseCalm := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)
  refine Leg.of_inv (SinksPhased start r u P N E) (fun q c ⟨h, s, z, f, tu, p⟩ => ?_) (fun q c _ h => ?_) fun q c n c' _ h t _ => ?_
  · have e : (c.p.ram 0x6DE).toNat = 48 := by rw [s.count]; rfl
    exact ⟨⟨s.entry, by omega, by omega, by omega, z⟩, f, tu, fun hp => ⟨N, by omega, p hp⟩⟩
  · rcases cases_ h with e | e
    · exact (timing_last h.entry e h.free).1
    · exact (timing_run h.entry e h.free).1
  · rcases cases_ h with e | e
    · have e1 : (c.p.ram 0x6DE).toNat = 1 := by rw [e]; rfl
      obtain ⟨safe, run⟩ := timing_last h.entry e h.free
      obtain ⟨rfl, e'⟩ := run n c' t
      rcases e'.ram with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · refine .inl ?_
        have k : c'.p.ram 0x6DE = c.p.ram 0x6DE := r2.1 _ (by decide)
        exact ⟨⟨{ e' with ram := r1 }, by rw [k]; exact h.some, by rw [k]; exact h.most, by rw [k]; have := h.clock; omega,
          fun i hi => (r2.1 i (by revert i; decide)).trans (h.same i hi)⟩, (r2.1 _ (by decide)).trans h.free, (r2.1 _ (by decide)).trans h.turn, fun hp =>
          let ⟨M, hM, ph⟩ := h.phase hp; ⟨M, by rw [k]; exact hM, (ph.stayed (r2.1 _ (by decide)) 1).mono (Nat.le_refl _) (by omega)⟩⟩
      · obtain ⟨z, m, kn, s, z0, z1⟩ := r1
        have old {i : UInt16} (hi : i ∈ phaseCalm) : c'.p.ram i = c.p.ram i :=
          (s.2.2 i (by revert i; decide) (by revert i; decide) (by revert i; decide)).trans (z1 i hi)
        refine .inr ⟨?_, ?_, fun a n1 n2 n3 => by rw [s.2.2 a n1 n2 n3]; exact m.glob a, fun i hi => (old (sub hi)).trans (h.same i hi),
          (old (by decide)).trans h.free, (old (by decide)).trans h.turn, fun hp => ?_⟩
        · have := h.clock
          omega
        · refine leaving_of { e' with ram := ⟨z, m, kn, s, fun i hi => z1 i (sub hi)⟩ } (e'.aligned safe t (r2.trans ?_))
          simpa [VS.mem] using VS.sub_sound descent_flags (h.entry.ram.mem.glob 0x1FD)
        · obtain ⟨M, hM, ph⟩ := h.phase hp
          have k : c'.p.ram 0x77F = phaseDown (c.p.ram 0x77F) := by
            rw [s.2.2 _ (by decide) (by decide) (by decide), z0, phaseTick_down ph.small]
          exact (ph.moved k 0).mono (by omega) (by omega)
    · obtain ⟨safe, run⟩ := timing_run h.entry e h.free
      obtain ⟨rfl, e'⟩ := run n c' t
      obtain ⟨g1, g2⟩ := timing_frame e'.ram.2
      have entry' : Entry descent.Between c' := { e' with ram := e'.ram.1 }
      have size : Untold r c' := fun i hi => (g2 i (sub hi)).trans (h.same i hi)
      have free' : c'.p.ram 0x747 = 0 := (g2 _ (by decide)).trans h.free
      have turn' : c'.p.ram 0x753 = u := (g2 _ (by decide)).trans h.turn
      refine .inl ?_
      rcases g1 with ⟨k, p⟩ | ⟨two, k, p⟩
      · exact ⟨⟨entry', by rw [k]; exact h.some, by rw [k]; exact h.most, by rw [k]; have := h.clock; omega, size⟩, free', turn', fun hp =>
          let ⟨M, hM, ph⟩ := h.phase hp; ⟨M, by rw [k]; exact hM, (ph.stayed p 1).mono (Nat.le_refl _) (by omega)⟩⟩
      · have two := UInt8.le_iff_toNat_le.1 two
        have e2 : (2 : UInt8).toNat = 2 := rfl
        have e1 : (1 : UInt8).toNat = 1 := rfl
        have k : (c'.p.ram 0x6DE).toNat = (c.p.ram 0x6DE).toNat - 1 := by
          rw [k, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by omega))]; rfl
        have := h.most
        have := h.clock
        refine ⟨⟨entry', by omega, by omega, by omega, size⟩, free', turn', fun hp => ?_⟩
        obtain ⟨M, hM, ph⟩ := h.phase hp
        rw [phaseTick_down ph.small] at p
        exact ⟨M + 1, by omega, (ph.moved p 0).mono (Nat.le_refl _) (by omega)⟩

/-- **The descent, with the phase**: at least 48 handler runs on the way move `$77F`. Whose turn it is, `$753`, stays.
`P`: with `True` the phase is followed, with `False` nothing is asked of it. -/
theorem descent_turn (r : Ram) (u : UInt8) (P : Prop) (N E T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Sinking c ∧ Untold r c ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x753 = u ∧ (P → Phased N E q c.p.ram))
      fun q c => start + 48 ≤ q ∧ Leaving c ∧ Within c ∧ Untold r c ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x753 = u ∧ (P → Phased (N + 48) E q c.p.ram) :=
  descent_spec ▸ descent_area_turn r u P N E T start

theorem descent_phased (r : Ram) (N E T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Sinking c ∧ Untold r c ∧ c.p.ram 0x747 = 0 ∧ Phased N E q c.p.ram)
      fun q c => start + 48 ≤ q ∧ Leaving c ∧ Within c ∧ Untold r c ∧ c.p.ram 0x747 = 0 ∧ Phased (N + 48) E q c.p.ram :=
  fun q₀ c₀ ⟨h1, h2, h3, h4, h5⟩ => ((descent_turn r (c₀.p.ram 0x753) True N E T start).mono (fun _ _ h => h)
    fun _ _ _ ⟨a, b, c, d, e, _, f⟩ => ⟨a, b, c, d, e, f trivial⟩) q₀ c₀ ⟨h1, h2, h3, h4, rfl, fun _ => h5⟩

#print axioms descent_turn
#print axioms descent_phased
end Smb.Level.Room
