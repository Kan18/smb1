import Smb.Level.Pipe.LaunchChecks
import Smb.Level.Play.LaunchSky

/-!
# The cuts of a frame of the launch, with their proofs

`flyJoint` is his routine: what `Sky.move` says of it is needed for the narrow sets of the area. `landJoint` is the
landing, and `timerJoint` the game timer, whose tick is `stSegC_gameTimer`.
-/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride
open Smb.Bound.SpeedLink (HC hc)

theorem mem_setCells {b : Box} {l : Cells} {d : UInt16 × VS} (h : d ∈ (setCells b l).cells) : d ∈ b.cells ∨ d ∈ l := by
  have go : ∀ (l acc : Cells), d ∈ l.foldl (fun acc d => Cells.set acc d.1 d.2) acc → d ∈ acc ∨ d ∈ l := by
    intro l
    induction l with
    | nil => exact fun _ h => .inl h
    | cons e l ih =>
      intro acc h
      rcases ih _ h with h | h
      · rcases mem_set h with rfl | h
        · exact .inr List.mem_cons_self
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
  exact go l b.cells h

theorem open_of {r : Ram} (m : launchA.Mem r) : OpenAt r := by
  have o (a : UInt16) (u : UInt8) (h : (a, VS.set [u]) ∈ openCells) := open_one m a u h
  refine ⟨?_, by rw [o 0x754 1 (by simp [openCells])]; decide, by rw [o 0x490 0xFF (by simp [openCells])]; decide, by rw [o 0x74E 1 (by simp [openCells])]; decide⟩
  have h := (span_mem (by decide)).1 (open_mem m (d := (0x755, span 0 0x4F)) (by simp [openCells]))
  have h : r 0x755 < 0x50 := UInt8.lt_iff_toNat_lt.2 (Nat.lt_succ_of_le h.2)
  simp only [flat, hc, o 0x6D 0 (by simp [openCells]), o 0x71A 0 (by simp [openCells]), o 0x71C 0 (by simp [openCells]), o 0x71B 0 (by simp [openCells]), o 0x71D 0xFF (by simp [openCells]),
    o 0x3A1 0 (by simp [openCells]), h]
  rfl

theorem spot_height {a : Nat} {b : Ram} (h : Spot a b) : (∃ l ∈ heights, ∀ d ∈ l, d.2.mem (b d.1) = true) ∧ (span 0x15 0xB4).mem (b 0xCE) = true := by
  have one {a : UInt16} {u : UInt8} (h : b a = u) : (VS.set [u]).mem (b a) = true := by simp [VS.mem, h]
  rcases h with ⟨_, h1, h2, h3, h4⟩ | ⟨_, h2, h3, h4⟩ | ⟨_, h1, h2, h3, h4⟩
  · refine ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), fun d hd => ?_⟩, by rw [h2]; native_decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact one h1
    · exact one h2
    · exact one h3
    · exact one h4
  · have k := airs_step h2 h4
    have k1 : 0x15 ≤ b 0xCE ∧ b 0xCE < 0xB0 := by
      have k1 := k.2.1; have k2 := k.2.2.1
      simp only [airOf, cat] at k1 k2
      generalize b 0xCE = c at *; generalize b 0x416 = d at *
      clear k h4 one
      constructor <;> bv_decide
    have l1 := UInt8.le_iff_toNat_le.1 k1.1
    have l2 := UInt8.lt_iff_toNat_lt.1 k1.2
    change 21 ≤ _ at l1; change _ < 176 at l2
    refine ⟨⟨_, List.mem_cons_self, fun d hd => ?_⟩, (span_mem (by decide)).2 (by omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact one h3
    · exact (span_mem (by decide)).2 (show 0x15 ≤ (b 0xCE).toNat ∧ (b 0xCE).toNat ≤ 0xAF by omega)
  · have l1 := UInt8.le_iff_toNat_le.1 h2
    have l2 := UInt8.lt_iff_toNat_lt.1 h3
    have l3 := UInt8.lt_iff_toNat_lt.1 h4
    change 176 ≤ _ at l1; change _ < 181 at l2; change _ < 6 at l3
    refine ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun d hd => ?_⟩, (span_mem (by decide)).2 (by omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact one h1
    · exact (span_mem (by decide)).2 (show 0xB0 ≤ (b 0xCE).toNat ∧ (b 0xCE).toNat ≤ 0xB4 by omega)
    · exact (span_mem (by decide)).2 (show 0 ≤ (b 0x9F).toNat ∧ (b 0x9F).toNat ≤ 5 by omega)

theorem moved_narrow {i a : Nat} {x b : Ram} (m : launchA.Mem x) (v : Moved i a x b) : ∀ d ∈ narrow, d.2.mem (b d.1) = true := by
  have one {a : UInt16} {u : UInt8} (h : b a = u) : (VS.set [u]).mem (b a) = true := by simp [VS.mem, h]
  have f := v.flat
  simp only [flat, hc, Bool.and_eq_true, beq_iff_eq] at f
  have n86 : (b 0x86).toNat ≤ 0x4F := by have := v.near; unfold posn at this; omega
  intro d hd
  simp only [narrow, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one f.1.1.1.1.1.1
  · exact (span_mem (by decide)).2 ⟨Nat.zero_le _, n86⟩
  · exact one v.page
  · exact (spot_height v.spot).2
  · show (span 0 0x4F).mem (b 0x3AD) = true
    rw [v.rel]; exact (span_mem (by decide)).2 ⟨Nat.zero_le _, n86⟩
  · exact one v.duck
  · exact one f.1.1.1.1.1.2
  · exact one f.1.1.1.2
  · exact one f.1.1.1.1.2
  · exact one f.1.1.2
  · exact one (v.count.1.trans (open_one m _ _))
  · exact one (v.count.2.trans (open_one m _ _))

/-- **His routine.** -/
def flyJoint : Joint launchA where
  cut := launchMove
  eff := Launched
  need x := ∀ b, OpenAt x → Stepped x b → ∃ i a, Moved i a x b
  sound := by
    intro x c hpc hpre f need
    have hh := f.hold
    have hpre : (moveCut launchA.G).pre x = true := hpre
    simp only [moveCut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpre
    obtain ⟨⟨⟨hs, hpf⟩, hc⟩, hlt⟩ := hpre
    have val {a : UInt16} {u : UInt8} (h : (a, VS.set [u]) ∈ (0x0E, VS.set [8]) :: moveStack) : c.p.ram a = u := by
      simpa [VS.mem] using VS.sub_sound (hc _ h) (known_mem hh a)
    have fl := mem_flags _ (VS.sub_sound hpf hh.p)
    have o := open_of f.mem
    have mv := launchB.move launchB_limits launch_move (c := c) ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans hs⟩ fl (val (by simp))
      (by
        intro e he
        have he : e ∈ ([(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)] : List (UInt16 × UInt8)) := he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact val (by simp [moveStack]))
      (f.mem.widen launch_wider)
    rw [launch_spec] at mv
    refine mv.mono ?_
    rintro c' ⟨q, st⟩
    obtain ⟨i, a, v⟩ := need _ o st
    have m' : launchA.Mem c'.p.ram := launch_narrow q.mem (moved_narrow f.mem v)
    obtain ⟨⟨l, hl, hv⟩, _⟩ := spot_height v.spot
    refine ⟨⟨_, List.mem_flatMap.2 ⟨_, List.mem_singleton.2 rfl, List.mem_map.2 ⟨l, hl, rfl⟩⟩, q.here.code, q.here.nmiOff, ?_, m'⟩, ⟨o, st⟩,
      fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩
    refine ⟨q.here.pc, q.here.sp.trans hs.symm, rfl, rfl, rfl, flags_mem _ q.flags, q.here.i, q.here.bad, ?_, m'.glob, fun _ _ => rfl⟩
    intro d hd
    rcases mem_setCells hd with hd | hd
    · obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
      rw [q.same _ (by simpa using hlt d hd) (by simpa using hn)]; exact hh.cells d hd
    · exact hv d hd

/-- The landing. -/
def landJoint : Joint launchA where
  cut := launchLand
  eff := Lands
  sound := fun {x c} _ hpre f _ => by
    have h : (span 0xB0 0xB4).mem (c.p.ram 0xCE) = true := VS.sub_sound hpre (known_mem f.hold 0xCE)
    refine Thru.here f.hold.bad (f.mem.quiet launch_limits) ⟨⟨x, List.mem_singleton.2 rfl, f⟩, ⟨rfl, ?_⟩, fun _ _ => rfl⟩
    exact UInt8.le_iff_toNat_le.2 ((span_mem (by decide)).1 h).1

/-! ## The timer -/

theorem ranges_gtF {a : UInt16} (h : Reader.gtF a = true) : inRanges timerRanges a = true := by
  simp only [Reader.gtF, inRanges, timerRanges, List.any_cons, List.any_nil, Bool.or_false] at *
  bv_decide

/-- The memory between `$AF35` and `$AF38` is that of `r`, but for the timer's cells. -/
def TimerInv (r x : Ram) : Prop :=
  Committed.Committed 52 33 x ∧ x 0x137 = 0 ∧ x 0x138 = 0 ∧ ∀ a, a < 0x800 → Reader.gtF a = false → x a = r a

theorem launch_buffer : ∃ n, n < launchA.rels.size ∧ launchA.rels[n]!.buf = true := by
  have : (List.range launchA.rels.size).any (fun n => launchA.rels[n]!.buf) = true := by native_decide
  obtain ⟨n, hn, h⟩ := List.any_eq_true.1 this
  exact ⟨n, List.mem_range.1 hn, h⟩

theorem launch_tick_pc (c : Plan.Core) (h : At 0xAF35 0xF9 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : launchA.Mem c.p.ram)
    (s1 : c.p.ram 0x1FA = 0x77) (s2 : c.p.ram 0x1FB = 0x81) (idle : c.p.ram 0x137 = 0 ∧ c.p.ram 0x138 = 0)
    (hi : c.p.ram 0x7F8 = 3 ∨ c.p.ram 0x7F8 = 4) (pg : c.p.ram 0xB5 < 2) (t0 : c.p.ram 0x787 = 0) :
    Thru launchA.spec V c fun c' => launchA.Across 0xAF38 0xF9 timerRanges c.p.ram c' ∧ Ticks c.p.ram c'.p.ram := by
  have table := Area.stretch launch_tick h fl (fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, t0]
    · rcases hi with h | h <;> simp [VS.mem, h]) m
  obtain ⟨n, hn, hb⟩ := launch_buffer
  have seg := Reader.stSegC_gameTimer (I := TimerInv c.p.ram) 52 33 (by decide) (by decide) (by decide)
    (fun x h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun x y h hc same _ h7 h8 => ⟨hc, h7, h8, fun a ha hg => (same a ha hg).trans (h.2.2.2 a ha hg)⟩)
    c.p.ram (by rw [open_one m 0x770 1]; decide) (by rw [open_one m 0x0E 8]; decide)
    (by rw [open_one m 0x0E 8]; decide) pg t0
    (by
      generalize c.p.ram 0x7F9 = u; generalize c.p.ram 0x7FA = v
      rcases hi with h | h <;> rw [h] <;> bv_decide)
  have start : Stage (TimerInv c.p.ram) c.p.ram 0xAF35 0xF9 c :=
    ⟨h, fun _ _ => rfl, ⟨(m.rel n hn).2 hb, idle.1, idle.2, fun _ _ _ => rfl⟩, by
      intro e he
      have he : e ∈ ([(0x1FA, 0x77), (0x1FB, 0x81)] : List (UInt16 × UInt8)) := he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact s1
      · exact s2⟩
  refine ((table.runC seg start List.mem_cons_self (fun _ q => q.here.pc) (fun _ h => h)).mono_avoid
    fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨q, st⟩
  refine ⟨q, q.same, ⟨st.inv.2.1, st.inv.2.2.1⟩, .inr ?_⟩
  rw [st.agree 0x7F8 (by decide), st.agree 0x7F9 (by decide), st.agree 0x7FA (by decide)]
  rfl

/-- **The game timer.** -/
def timerJoint : Joint launchA where
  cut := launchTimer
  eff := Ticks
  need r := (r 0x137 = 0 ∧ r 0x138 = 0) ∧ (r 0x7F8 = 3 ∨ r 0x7F8 = 4) ∧ r 0xB5 < 2
  sound := by
    intro x c hpc hpre f ⟨idle, hi, pg⟩
    have hh := f.hold
    simp only [launchTimer, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpre
    obtain ⟨⟨⟨hs, hpf⟩, hc⟩, hlt⟩ := hpre
    have fl := mem_flags _ (VS.sub_sound hpf hh.p)
    have s1 : c.p.ram 0x1FA = 0x77 := by simpa [VS.mem] using VS.sub_sound (hc (0x1FA, .set [0x77]) (by simp)) (known_mem hh 0x1FA)
    have s2 : c.p.ram 0x1FB = 0x81 := by simpa [VS.mem] using VS.sub_sound (hc (0x1FB, .set [0x81]) (by simp)) (known_mem hh 0x1FB)
    have here : At 0xAF35 0xF9 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans hs⟩
    have run : Thru launchA.spec V c fun c' => launchA.Across 0xAF38 0xF9 timerRanges c.p.ram c' ∧ Ticks c.p.ram c'.p.ram := by
      by_cases t0 : c.p.ram 0x787 = 0
      · exact launch_tick_pc c here fl f.mem s1 s2 idle hi pg t0
      · have table := Area.stretch launch_stand here fl (fun d hd => by
          rw [List.mem_singleton.1 hd]
          refine (span_mem (by decide)).2 ⟨?_, Nat.le_of_lt_succ (c.p.ram 0x787).toNat_lt⟩
          rcases Nat.eq_zero_or_pos (c.p.ram 0x787).toNat with h | h
          · exact absurd (UInt8.toNat.inj h) t0
          · exact h) f.mem
        refine (table.mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono fun c' q => ?_
        have wide {a : UInt16} (h : inRanges timerRanges a = false) : inRanges [(0x1F8, 0x1F9)] a = false := by
          simp only [inRanges, timerRanges, List.any_cons, List.any_nil, Bool.or_false] at *
          bv_decide
        have k {a : UInt16} (lt : a < 0x800) (h : inRanges [(0x1F8, 0x1F9)] a = false) := q.same a lt h
        exact ⟨⟨q.here, q.flags, q.mem, fun a lt h => k lt (wide h)⟩, fun a lt h => k lt (wide h),
          ⟨(k (by decide) (by decide)).trans idle.1, (k (by decide) (by decide)).trans idle.2⟩,
          .inl ⟨k (by decide) (by decide), k (by decide) (by decide), k (by decide) (by decide)⟩⟩
    refine run.mono ?_
    rintro c' ⟨q, tk⟩
    refine ⟨⟨_, List.mem_singleton.2 rfl, q.here.code, q.here.nmiOff, ?_, q.mem⟩, tk, fun a ha => q.same a (by revert a; decide) (by revert a; decide)⟩
    refine ⟨q.here.pc, q.here.sp.trans hs.symm, rfl, rfl, rfl, flags_mem _ q.flags, q.here.i, q.here.bad, ?_, q.mem.glob, fun _ _ => rfl⟩
    intro d hd
    obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
    rw [q.same _ (by simpa using hlt d hd) (by simpa using hn)]; exact hh.cells d hd

end Smb.Level.Pipe
