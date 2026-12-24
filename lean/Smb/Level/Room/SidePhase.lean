import Smb.Level.Room.SidePhaseTail
import Smb.Level.Room.DescentPhase
import Smb.Level.Room.Side

/-!
# The phase `$77F` on the way into the side pipe

As `Side`, with `$747 = 0` at the start. A frame is paused and leaves `$77F` and the count `$6DE` alone, or it moves `$77F` and takes 1 off
the count. So at least 160 runs move `$77F` before the walk is over (`side_phased_as`).
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- What the frames leave alone, but for the count and `$77F`. -/
def paced : List UInt16 := 0x747 :: steadies

/-! ## A frame that is not the last -/

theorem pacing_kinds {st : Cells}
    (head : aside.tripOk sidePhaseHints (some (0xAEF6, lastGoing)) none pacing (cuts2 pacingHead) [gateBox (st ++ notFrozen)] [] = true)
    (within : (pacing.cells ++ (st ++ notFrozen).map (·.1)).all pacing.held.contains = true) :
    aside.Kinds pacing.held (st ++ notFrozen) (0xAEF6, lastGoing) pacing pacingHead pacing [] where
  start := pacing_start
  gate := ⟨_, pacing_gate⟩
  head := ⟨_, head⟩
  tail := ⟨_, pacing_tail⟩
  within := within
  ext := aside_routine
  low := aside_low

/-- Up to the gate and past the timers. -/
theorem pacing_gone {m : Follow} {es : List (Smb.Level.Play.Kind × (Ram → Ram → Prop) × Follow)} {r s : Ram}
    (t : Trip false true pacing ((.must, fun r r' => r' = r, pacing) :: (.gate, Phasing, m) :: (.must, fun r r' => r' = r, m) :: es) r s) :
    ∃ c, c 0x77F = phaseTick (r 0x77F) ∧ (∀ i ∈ 0x6DE :: paced, c i = r i) ∧ ∃ b, m.Still c b ∧ Trip false true m es b s := by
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

/-- What a frame that is not the last does: nothing, if the game is paused, or the count goes down by 1 and `$77F` moves. -/
theorem pacing_frame {r r' : Ram} (h : Halves lastGoing pacing (effs2 pacingHead) pacing (effs2 ([] : List (Station aside))) r r') :
    ((r' 0x6DE = r 0x6DE ∧ r' 0x77F = r 0x77F) ∨ r 0x6DE ≠ 1 ∧ r' 0x6DE = r 0x6DE - 1 ∧ r' 0x77F = phaseTick (r 0x77F)) ∧ ∀ i ∈ paced, r' i = r i := by
  rcases h with t | ⟨s, _, t1, t2⟩
  · have s := paused (es := effs2 (pacingHead.drop 2)) t (by decide)
    exact ⟨.inl ⟨s.1 _ (by decide), s.1 _ (by decide)⟩, fun i hi => s.1 i (by revert i; decide)⟩
  · obtain ⟨c, p, k, b, st, t⟩ := pacing_gone t1
    obtain ⟨y, z, g1, ⟨g2, g3, g4⟩, _, g5⟩ := Trip.must t
    obtain ⟨_, h5⟩ : _ ∧ pacing.Still s r' := t2
    have k {i : UInt16} (hi : i ∈ 0x6DE :: paced) : y i = r i :=
      (g1.1 i (by revert i; decide)).trans ((st.1 i (by revert i; decide)).trans (k i hi))
    have l {i : UInt16} (hi : i ∈ pacing.held) : r' i = z i := (h5.1 i hi).trans (g5.1 i hi)
    rw [k (by simp)] at g2 g3
    refine ⟨.inr ⟨g2, (l (by decide)).trans g3, ?_⟩, fun i hi => ?_⟩
    · rw [l (by decide), g4 _ (by decide), g1.1 _ (by decide), st.1 _ (by decide), p]
    · exact (l (by revert i; decide)).trans ((g4 _ (by revert i; decide)).trans (k (List.mem_cons_of_mem _ hi)))

theorem pacing_run {c : Plan.Core} (e : Entry aside.Between c) (more : c.p.ram 0x6DE ≠ 1) (free : c.p.ram 0x747 = 0) :
    Safe aside.spec c ∧ ∀ n c', Tick aside.spec c n c' → n = 1 ∧
      Entry (fun r => aside.Between r ∧ Halves lastGoing pacing (effs2 pacingHead) pacing (effs2 ([] : List (Station aside))) c.p.ram r) c' := by
  have need : ∀ j ∈ pacingHead, ∀ r, j.2.1.need r := fun j hj r => by
    simp only [pacingHead, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> exact True.intro
  have cells {st : Cells} (h : ∀ d ∈ st, d.2.mem (c.p.ram d.1) = true) : ∀ d ∈ st ++ notFrozen, d.2.mem (c.p.ram d.1) = true := fun d hd => by
    rcases List.mem_append.1 hd with hd | hd
    · exact h d hd
    · rw [List.mem_singleton.1 hd]; simp [VS.mem, free]
  rcases low_or_high more with k | k
  · refine (pacing_kinds (st := stLow) pacing_headLow (by native_decide)).route e (cells fun d hd => ?_) (Needs2.trivial need _) fun s _ _ t => ?_
    · rw [List.mem_singleton.1 hd]; exact k
    · exact Needs2.trivial (fun _ h => absurd h List.not_mem_nil) _
  · refine (pacing_kinds (st := stHigh) pacing_headHigh (by native_decide)).route e (cells fun d hd => ?_) (Needs2.trivial need _) fun s _ _ t => ?_
    · rw [List.mem_singleton.1 hd]; exact k
    · exact Needs2.trivial (fun _ h => absurd h List.not_mem_nil) _

/-! ## The last frame -/

/-- What the last frame leaves if it is not paused: as `Shut`, and `$77F` has moved. -/
def ShutPaced (r r' : Ram) : Prop :=
  ∃ z, aside.Mem z ∧ Knows sideDown z ∧ Closed z r' ∧ z 0x77F = phaseTick (r 0x77F) ∧ ∀ i ∈ paced, z i = r i

def Halts (r r' : Ram) : Prop := aside.Mem r' ∧ (r' 0x340 = 0 ∨ r' 0x773 = 6) ∧ pacing.Still r r'

theorem pacingLast_free : ∀ j ∈ pacingLastHead, ∀ r, j.2.1.need r := fun j hj r => by
  simp only [pacingLastHead, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> exact True.intro

theorem pacing_closing {r z : Ram} (t : Trip false true pacing (effs2 pacingLastHead) r z) : z 0x77F = phaseTick (r 0x77F) ∧ ∀ i ∈ paced, z i = r i := by
  obtain ⟨c, p, k, b, st, _, t⟩ := pacing_gone t
  exact ⟨(t.1 _ (by decide)).trans ((st.1 _ (by decide)).trans p),
    fun i hi => (t.1 i (by revert i; decide)).trans ((st.1 i (by revert i; decide)).trans (k i (List.mem_cons_of_mem _ hi)))⟩

theorem pacing_last_body {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (one : c.p.ram 0x6DE = 1) (free : c.p.ram 0x747 = 0) (mm : aside.Mem c.p.ram) :
    Thru aside.spec [] c fun c' => At 0x8178 0xFB c' ∧ c'.p.regs.p &&& 0x3C = 0x24 ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧
      (Halts c.p.ram c'.p.ram ∨ ShutPaced c.p.ram c'.p.ram) := by
  have hl := aside_limits
  have ext := aside_routine
  refine (Area.start pacing_start h hf h2 mm).bind fun c1 R => ?_
  have w1 {a : UInt16} (ha : a ∈ pacing.held) : c1.p.ram a = c.p.ram a := R.same a (List.mem_append_right _ ha)
  have f1 : aside.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) hl ext _ _ _ _ pacing_gate (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
  obtain rfl := Option.some.inj e
  obtain ⟨y, hy, f2⟩ := box
  obtain rfl := List.mem_singleton.1 hy
  have w2 {a : UInt16} (ha : a ∈ pacing.held) : c2.p.ram a = c.p.ram a := (t.2.1 a ha).trans (w1 ha)
  have s2 : ∀ a ∈ saved, c2.p.ram a = c.p.ram a := fun a ha => (same a ha).trans (R.same a (List.mem_append_left _ ha))
  have still : pacing.Still c.p.ram c2.p.ram := ⟨fun a ha => w2 ha, fun _ h => absurd h List.not_mem_nil⟩
  have f2' : aside.Fit (gateBox (stLastGo ++ notFrozen)) c2 := by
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
  refine (Thru.drop (Area.trip hl ext _ _ _ _ _ pacing_lastHead (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f2' (Needs2.trivial pacingLast_free _))).bind fun c3 T => ?_
  replace T := T.after s2 still
  cases T with
  | done a b d e s t => exact Thru.here a.bad (d.quiet hl) ⟨a, b, s, .inl ⟨d, e, paused (es := effs2 (pacingLastHead.drop 2)) t (by decide)⟩⟩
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
  refine ⟨h1, h2, fun a ha => ?_, .inr ⟨_, f3.mem, kn, h3, pacing_closing t⟩⟩
  exact (h3.2.2 a (by revert a; decide) (by revert a; decide) (by revert a; decide)).trans (s a ha)

theorem pacing_last {c : Plan.Core} (he : Entry aside.Between c) (one : c.p.ram 0x6DE = 1) (free : c.p.ram 0x747 = 0) :
    Safe aside.spec c ∧ ∀ n c', Tick aside.spec c n c' → n = 1 ∧
      Entry (fun r => (aside.Between r ∧ pacing.Still c.p.ram r) ∨ (ShutPaced c.p.ram r ∧ r 0x1FD = c.p.ram 0x1FD)) c' := by
  have quiet : aside.spec.out c.p.ram = false := he.ram.mem.quiet aside_limits
  have hfl : c.p.regs.p &&& 0x3C = 0x24 := he.flags.trans (saved_flags _ he.frame.saved.1 he.ram.decimal)
  refine handler_of (r₀ := c.p.ram) quiet (fun {δ} _ t ht head => ?_) { he with ram := rfl }
  subst ht
  have pre := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t he.code he.pc he.sp he.bad he.i he.frame.ctrl
    (fun _ _ => rfl) trivial
  have q5 : Flags.Q (Mach.run 5 t) := prologue_flags t he.code pre hfl
  have ram5 : (Mach.run 5 t).core.p.ram = t.core.p.ram := pre.ram 5 (Nat.le_refl _)
  have body := pacing_last_body (c := (Mach.run 5 t).core) head.here q5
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
    · refine UInt8.lt_iff_toNat_lt.2 ((small_mem (n := 0x80) (by decide)).1 (VS.sub_sound aside_low ?_))
      rcases d with ⟨d1, _⟩ | ⟨z, d1, _, d3, _⟩
      · exact d1.glob 0x778
      · rw [d3.2.2 0x778 (by decide) (by decide) (by decide)]; exact d1.glob 0x778

/-! ## The leg -/

/-- On the way, not frozen, and with at least as many moves of `$77F` left as the count stands for. -/
structure SidesPhased (goal : Nat) (v w : UInt8) (k N E : Nat) (q : Nat) (c : Plan.Core) : Prop extends Sides goal v w k q c where
  free : c.p.ram 0x747 = 0
  phase : ∃ M, N ≤ M + frames (c.p.ram 0x6DE) ∧ Phased M E q c.p.ram

theorem side_area_phased {v w : UInt8} (T start k N E : Nat) :
    Leg aside.spec T (fun q c => start ≤ q ∧ Siding c ∧ Sized v w c ∧ Play.count c.p.ram = k ∧ c.p.ram 0x747 = 0 ∧ Phased N E q c.p.ram)
      fun q c => start + 160 ≤ q ∧ Exiting c ∧ Sized v w c ∧ Play.count c.p.ram = k ∧ c.p.ram 0x747 = 0 ∧ Phased (N + 160) E q c.p.ram := by
  have sub {i : UInt16} (hi : i ∈ steadies) : i ∈ paced := List.mem_cons_of_mem _ hi
  refine Leg.of_inv (SidesPhased (start + 160) v w k (N + 160) E) (fun q c ⟨h, s, z, u, f, p⟩ => ?_) (fun q c _ h => ?_) fun q c n c' _ h t _ => ?_
  · have most : 160 ≤ frames (c.p.ram 0x6DE) := by
      rcases s.count with e | e <;> rw [e] <;> decide
    exact ⟨⟨s.entry, by omega, z, u⟩, f, N, by omega, p⟩
  · by_cases e : c.p.ram 0x6DE = 1
    · exact (pacing_last h.entry e h.free).1
    · exact (pacing_run h.entry e h.free).1
  · obtain ⟨M, hM, ph⟩ := h.phase
    have clock := h.clock
    by_cases e : c.p.ram 0x6DE = 1
    · obtain ⟨safe, run⟩ := pacing_last h.entry e h.free
      obtain ⟨rfl, e'⟩ := run n c' t
      rcases e'.ram with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · obtain ⟨z, u⟩ := steady_sized (c' := c') (fun i hi => r2.1 i (by revert i; decide)) h.sized h.units
        have k6 : c'.p.ram 0x6DE = c.p.ram 0x6DE := r2.1 _ (by decide)
        exact .inl ⟨⟨{ e' with ram := r1 }, by rw [k6]; omega, z, u⟩, (r2.1 _ (by decide)).trans h.free, M, by rw [k6]; exact hM,
          (ph.stayed (r2.1 _ (by decide)) 1).mono (Nat.le_refl _) (by omega)⟩
      · obtain ⟨z, m, kn, s, z0, z1⟩ := r1
        have old {i : UInt16} (hi : i ∈ paced) : c'.p.ram i = c.p.ram i :=
          (s.2.2 i (by revert i; decide) (by revert i; decide) (by revert i; decide)).trans (z1 i hi)
        obtain ⟨sz, u⟩ := steady_sized (c' := c') (fun i hi => old (sub hi)) h.sized h.units
        rw [e, frames_one] at clock hM
        have k7 : c'.p.ram 0x77F = phaseDown (c.p.ram 0x77F) := by
          rw [s.2.2 _ (by decide) (by decide) (by decide), z0, phaseTick_down ph.small]
        refine .inr ⟨clock, ?_, sz, u, (old (by decide)).trans h.free, (ph.moved k7 0).mono (by omega) (by omega)⟩
        refine exiting_of { e' with ram := ⟨z, m, kn, s, fun i hi => z1 i (sub hi)⟩ } (e'.aligned safe t (r2.trans ?_))
        simpa [VS.mem] using VS.sub_sound aside_flags (h.entry.ram.mem.glob 0x1FD)
    · obtain ⟨safe, run⟩ := pacing_run h.entry e h.free
      obtain ⟨rfl, e'⟩ := run n c' t
      obtain ⟨g1, g2⟩ := pacing_frame e'.ram.2
      obtain ⟨z, u⟩ := steady_sized (c' := c') (fun i hi => g2 i (sub hi)) h.sized h.units
      have entry' : Entry aside.Between c' := { e' with ram := e'.ram.1 }
      have free' : c'.p.ram 0x747 = 0 := (g2 _ (by decide)).trans h.free
      refine .inl ?_
      rcases g1 with ⟨k6, p⟩ | ⟨more, k6, p⟩
      · exact ⟨⟨entry', by rw [k6]; omega, z, u⟩, free', M, by rw [k6]; exact hM, (ph.stayed p 1).mono (Nat.le_refl _) (by omega)⟩
      · have less := frames_less more
        rw [phaseTick_down ph.small] at p
        exact ⟨⟨entry', by rw [k6]; omega, z, u⟩, free', M + 1, by rw [k6]; omega, (ph.moved p 0).mono (Nat.le_refl _) (by omega)⟩

/-- **The side walk, with the phase**: at least 160 handler runs on the way move `$77F`. -/
theorem side_phased_as {v w : UInt8} (T start k N E : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Siding c ∧ Sized v w c ∧ Play.count c.p.ram = k ∧ c.p.ram 0x747 = 0 ∧ Phased N E q c.p.ram)
      fun q c => start + 160 ≤ q ∧ Exiting c ∧ Sized v w c ∧ Play.count c.p.ram = k ∧ c.p.ram 0x747 = 0 ∧ Phased (N + 160) E q c.p.ram :=
  aside_spec ▸ side_area_phased T start k N E

#print axioms side_phased_as
end Smb.Level.Room
