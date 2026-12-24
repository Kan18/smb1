import Smb.Bound.SweepOverOrder
import Smb.Bound.SweepReloadLeg

/-!
# The clock of the demo

`clock` counts the handler runs until `$7A2` can be 0. One run lowers it by at most 1: only the timer loop, Start and Select
write `$7A2` and `$77F`. So the title masks need not tell the two cells, and the demo is still known to be far away.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Slice Smb.Level Smb.Sim
open Smb.Level.Pipe

variable {δ : Type} [Device δ]

def slack (p : UInt8) : Nat := if p < 21 then p.toNat else if p ≤ 128 then 20 else 0
def clock (r : Ram) : Nat := 21 * (r 0x7A2).toNat + slack (r 0x77F)

/-! ## A piece that keeps something -/

theorem frame_step {rom : Cart} {n : Node} {h : Patch} {t : Plan.Mach δ} (code : Code rom t.p) (fit : Fits n t.p) (chk : verify rom n h = true) :
    ∀ a, a ∉ h.wr → (CPU.step.run t).2.p.ram a = t.p.ram a := by
  have checked : boxM rom (protect h.wr) #[] (spread h.bs) (n.view h.rd) = true := chk
  obtain ⟨⟨_, b, _, post⟩, _⟩ := row_step checked code (fit.source h.rd _)
  exact fun a ha => post.frame a (by simp [protect, ha])

theorem writes_step {f : UInt16 → Bool} {n : Node} {t : Plan.Mach δ} (code : Code cart t.p) (fit : Fits n t.p) (h : writesIn f n = true) :
    ∀ a, f a = false → (CPU.step.run t).2.p.ram a = t.p.ram a := by
  simp only [writesIn, Bool.and_eq_true] at h
  intro a ha
  exact frame_step code fit h.1 a fun m => by rw [List.all_eq_true.1 h.2 a m] at ha; exact Bool.noConfusion ha

theorem puts_step {a : UInt16} {v : VS} {n : Node} {t : Plan.Mach δ} (code : Code cart t.p) (fit : Fits n t.p) (h : puts a v n = true) :
    v.mem ((CPU.step.run t).2.p.ram a) = true := by
  unfold puts at h
  split at h
  · rename_i l e
    obtain ⟨⟨_, u, hu, f⟩, _⟩ := advance_sound code fit e
    have := List.all_eq_true.1 h u hu
    simp only [Bool.and_eq_true] at this
    exact VS.sub_sound this.2 (f.glob a)
  · exact Bool.noConfusion h

/-- `Reach.sweep` with an invariant `J` of the RAM, which each step from a state of a `keep` node preserves. -/
theorem Reach.guard {ord : Order} {stop : UInt16} {keep : Node → Bool} {fuel : Nat} {s : Node} {post : Mark → Bool} {J : Ram → Prop}
    (check : passes (guarded ord stop keep) fuel s post = true) (still : ∀ m, post m = true → Sweep.quiet m.node.g = true)
    (hold : ∀ {δ : Type} [Device δ] (t : Plan.Mach δ) (n : Node), Code cart t.p → Fits n t.p → keep n = true → J t.p.ram →
      J (CPU.step.run t).2.p.ram)
    {c : Plan.Core} (code : Code cart c.p) (off : c.ctrl &&& 0x80 = 0) (fit : Fits s c.p) (init : J c.p.ram) :
    Reach c fun d => Code cart d.p ∧ d.ctrl &&& 0x80 = 0 ∧ J d.p.ram ∧
      ∃ m ∈ (run (guarded ord stop keep) fuel s).ends, post m = true ∧ Fits m.node d.p ∧ m.node.reg.pc = stop := by
  obtain ⟨I, first, closed⟩ := passes_sound check
  intro δ _ t e k _
  subst e
  let P (j : Nat) : Prop := (∀ i, i < j → (Plan.Mach.run i t).p.bad = false ∧ pipeSpec.out (Plan.Mach.run i t).p.ram = false ∧
      Instruction t i ∧ ¬ Enables t i ∧ pcAt t i ≠ 0x8178 ∧ pcAt t i ≠ Plan.idlePC) ∧
    Code cart (Plan.Mach.run j t).p ∧ (Plan.Mach.run j t).ctrl &&& 0x80 = 0 ∧ J (Plan.Mach.run j t).p.ram ∧ ∃ b, I b (Plan.Mach.run j t).p
  let Q (m : Nat) : Prop := Soft t m ∧ Code cart (Plan.Mach.run m t).p ∧ (Plan.Mach.run m t).ctrl &&& 0x80 = 0 ∧ J (Plan.Mach.run m t).p.ram ∧
    ∃ x ∈ (run (guarded ord stop keep) fuel s).ends, post x = true ∧ Fits x.node (Plan.Mach.run m t).p ∧ x.node.reg.pc = stop
  have one (j : Nat) (h : P j) : (Soft t j ∧ pcAt t j ≠ 0x8178 ∧ pcAt t j ≠ Plan.idlePC ∧ P (j + 1)) ∨ Q j := by
    obtain ⟨before, hc, ho, hJ, b, hb⟩ := h
    have soft (h1 : (Plan.Mach.run j t).p.bad = false) (h2 : pipeSpec.out (Plan.Mach.run j t).p.ram = false) : Soft t j := by
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => (before i hi).2.2⟩
      · rcases Nat.eq_or_lt_of_le hi with rfl | lt
        · exact h1
        · exact (before i lt).1
      · rcases Nat.eq_or_lt_of_le hi with rfl | lt
        · exact h2
        · exact (before i lt).2.1
    rcases closed _ _ hb with mv | ⟨m, mem, hm, atStop, hp⟩
    · obtain ⟨n, hs, _, good⟩ := mv.here
      change ((gate n && n.reg.pc != 0x90CC && n.reg.pc != 0x8178) && keep n) = true at good
      simp only [gate, allows, Bool.and_eq_true, bne_iff_ne] at good
      obtain ⟨⟨⟨⟨⟨⟨rd, busy⟩, q⟩, _⟩, noClear⟩, noTail⟩, kept⟩ := good
      have a := hs.source [] (fun _ => false)
      have r : rmwOkBox (n.view []) = true := rd
      obtain ⟨code', next, d, hd, _⟩ := mv.next (Plan.Mach.run j t) rfl hc
      have h3 : pcAt t j ≠ 0x8178 := fun e => noTail (hs.pc.symm.trans e)
      have h4 : pcAt t j ≠ Plan.idlePC := fun e => busy (hs.pc.symm.trans e)
      refine .inl ⟨soft hs.bad (hs.quiet q), h3, h4, fun i hi => ?_, ?_, ?_, ?_, d, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with lt | rfl
        · exact before i lt
        · refine ⟨hs.bad, hs.quiet q, ⟨pc_of_box a r, fun e => noClear (hs.pc.symm.trans e), not_rmw_of_box hc a r⟩, not_enables ?_, h3, h4⟩
          rw [Slice.run_succ]; exact next
      · rw [Slice.run_succ]; exact code'
      · rw [Slice.run_succ]
        rcases next with e | e
        · rw [e]; exact ho
        · exact e
      · rw [Slice.run_succ]; exact hold _ n hc hs kept hJ
      · rw [Slice.run_succ]; exact hd
    · exact .inr ⟨soft hm.2.bad (hm.2.quiet (still m hp)), hc, ho, hJ, m, mem, hp, hm.2, beq_iff_eq.1 atStop⟩
  have go : ∀ j, j ≤ k → P j ∨ ∃ m, m ≤ k ∧ Q m := by
    intro j
    induction j with
    | zero => exact fun _ => .inl ⟨fun i hi => absurd hi (Nat.not_lt_zero i), code, off, init, false, first _ fit⟩
    | succ j ih =>
      intro hj
      rcases ih (by omega) with h | h
      · rcases one j h with ⟨_, _, _, h⟩ | h
        · exact .inl h
        · exact .inr ⟨j, by omega, h⟩
      · exact .inr h
  rcases go k (Nat.le_refl k) with h | ⟨m, hm, h⟩
  · rcases one k h with ⟨a, b, c, _⟩ | h
    · exact .inl ⟨a, b, c⟩
    · exact .inr ⟨k, Nat.le_refl k, h⟩
  · exact .inr ⟨m, hm, h⟩

/-! ## The timer loop -/

theorem ticks_checked : ticksOk = true := by native_decide

theorem gAt_paint_top {l : Cells} {a : UInt16} {v : UInt8} {t : VS} (g : Global) (h : (a, t) ∈ l) (all : ∀ u, (a, u) ∈ l → u.mem v = true) :
    (gAt (paint g l) a).mem v = true :=
  paint_mem all fun no => absurd h (no t)

theorem timer_keys (a : UInt16) (h : isTimer a = true) : ∃ t, (a, t) ∈ tickedCells := by
  have all : ((List.range 0x25).all fun i => tickedCells.any fun c => c.1 == (0x77F + i).toUInt16) = true := by native_decide
  have hi : 0x77F ≤ a.toNat ∧ a.toNat < 0x77F + 0x25 := by
    simp only [isTimer, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, UInt16.le_iff_toNat_le] at h
    rcases h with rfl | ⟨x, y⟩
    · decide
    · simp at x y; omega
  obtain ⟨c, hc, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 all (a.toNat - 0x77F) (List.mem_range.2 (by omega)))
  rw [beq_iff_eq, show 0x77F + (a.toNat - 0x77F) = a.toNat by omega] at e
  refine ⟨c.2, ?_⟩
  rw [show a = c.1 from (UInt16.ofNat_toNat (x := a)).symm.trans e.symm]; exact hc

theorem Fits.painted {n : Node} {p : Plain} (h : Fits n p) (l : Cells) (hl : ∀ a t, (a, t) ∈ l → t.mem (p.ram a) = true) :
    Fits ⟨n.reg, paint n.g l⟩ p :=
  ⟨h.pc, h.sp, h.a, h.x, h.y, h.p, h.i, h.bad, by simp [Node.view], fun a => paint_mem (hl a) fun _ => h.glob a, by simp⟩

/-- Behind the timers, from RAM `r`. -/
structure Ticked (r : Ram) (d : Plan.Core) : Prop where
  here : At 0x8119 0xFC d
  flags : regP.mem d.p.regs.p = true
  cells : ∀ a t, (a, t) ∈ tickedCells → t.mem (d.p.ram a) = true
  same : ∀ a, isTimer a = false → d.p.ram a = r a
  time : clock r ≤ clock d.p.ram + 1

theorem tick_piece {v : UInt8} {p : VS} {post : Node → Bool} (ok : tickOk v p post = true) {c : Plan.Core} (code : Code cart c.p)
    (off : c.ctrl &&& 0x80 = 0) (fit : Fits timerBase c.p) (hv : c.p.ram 0x7A2 = v) (hp : p.mem (c.p.ram 0x77F) = true)
    (good : ∀ n (r : Plain), post n = true → Fits n r → clock c.p.ram ≤ clock r.ram + 1) : Reach c (Ticked c.p.ram) := by
  refine (Reach.guard (J := fun r => ∀ a, isTimer a = false → r a = c.p.ram a) ok (fun m h => ?_) (fun t n hc hs k J a ha => ?_) code off
    (fit.painted _ fun a t ht => ?_) fun _ _ => rfl).mono ?_
  · simp only [Bool.and_eq_true] at h; exact h.1.1.1.1
  · rw [writes_step hc hs k a ha]; exact J a ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [VS.mem, hv]
    · exact hp
  · rintro d ⟨code', off', J, m, _, h, f, pc⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨_, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨⟨f.pc.trans pc, code', f.bad, f.i, off', f.sp.trans h4⟩, VS.sub_sound h2 f.p,
      fun a t ht => VS.sub_sound (List.all_eq_true.1 h3 _ ht) (f.glob a), J, good _ _ h5 f⟩

theorem timers {c : Plan.Core} (code : Code cart c.p) (off : c.ctrl &&& 0x80 = 0) (fit : Fits timerBase c.p) : Reach c (Ticked c.p.ram) := by
  have hv : (VS.set ((List.range 24).map fun i => (i+1).toUInt8)).mem (c.p.ram 0x7A2) = true :=
    VS.sub_sound (show (gAt timerBase.g 0x7A2).sub _ = true by native_decide) (fit.glob _)
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at hv
  obtain ⟨i, hi, e⟩ := hv
  have ok := List.all_eq_true.1 ticks_checked i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨small, large⟩, neg⟩ := ok
  have vn : (c.p.ram 0x7A2).toNat = i + 1 := by rw [← e]; simp [UInt8.toNat_ofNat']; omega
  have less : ((i+1).toUInt8 - 1).toNat = i := by
    rw [show (i+1).toUInt8 - 1 = i.toUInt8 by simp [Nat.toUInt8, UInt8.ofNat_add]]
    simp [UInt8.toNat_ofNat']; omega
  have mem_filter {q : UInt8 → Bool} {x : UInt8} (h : q x = true) : (VS.set (allBytes.filter q)).mem x = true := by
    simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_filter]
    exact ⟨mem_allBytes x, h⟩
  have start : clock c.p.ram = 21 * (i + 1) + slack (c.p.ram 0x77F) := by rw [clock, vn]
  by_cases h1 : c.p.ram 0x77F < 21
  · have hn : (c.p.ram 0x77F).toNat < 21 := by simpa [UInt8.lt_iff_toNat_lt] using h1
    have one := List.all_eq_true.1 small (c.p.ram 0x77F).toNat (List.mem_range.2 hn)
    rw [show (c.p.ram 0x77F).toNat.toUInt8 = c.p.ram 0x77F from UInt8.ofNat_toNat] at one
    refine tick_piece one code off fit e.symm (by simp [VS.mem]) fun n r h f => ?_
    rw [start, slack, if_pos h1]
    split at h
    · rename_i z
      simp only [Bool.and_eq_true] at h
      rw [clock, f.byte h.1, f.byte h.2, less, beq_iff_eq.1 z]
      simp [slack]; omega
    · rename_i z
      simp only [Bool.and_eq_true] at h
      have z : c.p.ram 0x77F ≠ 0 := by simpa using z
      have zn : (c.p.ram 0x77F).toNat ≠ 0 := fun x => z (UInt8.toNat_inj.1 x)
      have mn : (c.p.ram 0x77F - 1).toNat = (c.p.ram 0x77F).toNat - 1 := by
        rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by simp; omega))]; rfl
      rw [clock, f.byte h.1, f.byte h.2, e, vn, slack, if_pos (UInt8.lt_iff_toNat_lt.2 (by rw [mn]; simp; omega)), mn]
      omega
  · by_cases h2 : c.p.ram 0x77F ≤ 128
    · have h1' : 21 ≤ c.p.ram 0x77F := UInt8.not_lt.1 h1
      refine tick_piece large code off fit e.symm (mem_filter (by simp [h1', h2])) fun n r h f => ?_
      simp only [Bool.and_eq_true] at h
      have hm := VS.sub_sound h.2 (f.glob _)
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_filter, Bool.and_eq_true] at hm
      obtain ⟨_, lo, hi'⟩ := hm
      have : 20 ≤ slack (r.ram 0x77F) := by
        unfold slack
        split
        · simpa [UInt8.le_iff_toNat_le] using lo
        · rw [if_pos (UInt8.le_trans hi' (by decide))]; exact Nat.le_refl _
      rw [start, slack, if_neg h1, if_pos h2, clock, f.byte h.1, e, vn]
      omega
    · have h2' : 129 ≤ c.p.ram 0x77F := by
        have := UInt8.not_le.1 h2
        simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at *
        simp at *; omega
      refine tick_piece neg code off fit e.symm (mem_filter (by simp [h2'])) fun n r h f => ?_
      simp only [Bool.and_eq_true] at h
      rw [start, slack, if_neg h1, if_neg h2, clock, f.byte h.1, f.byte h.2, less]
      simp [slack]; omega

theorem tick_values {v : UInt8} (pos : 1 ≤ v.toNat) (small : v.toNat < 25) :
    (VS.set ((List.range 24).map fun i => (i+1).toUInt8)).mem v = true := by
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨v.toNat - 1, by omega, by rw [show v.toNat - 1 + 1 = v.toNat by omega]; exact UInt8.ofNat_toNat⟩

theorem ticked_g (n : Node) (vs : VS) (h : vs = .set ((List.range 24).map fun i => (i+1).toUInt8)) :
    ticked n = between 0x8119 regP (paint n.g (tickedCells ++ [(0x7A2, vs)])) := by subst h; rfl

section
attribute [local irreducible] tickedCells ticked

theorem Ticked.fits {r : Plain} {d : Plan.Core} (T : Ticked r.ram d) {j : Node} (fj : Fits j r) (pos : 1 ≤ (d.p.ram 0x7A2).toNat)
    (small : (d.p.ram 0x7A2).toNat < 25) : Fits (ticked j) d.p := by
  have vals := tick_values pos small
  rw [ticked_g j _ rfl]
  generalize VS.set ((List.range 24).map fun i => (i+1).toUInt8) = vs at vals ⊢
  refine ⟨T.here.pc, T.here.sp, rfl, rfl, rfl, T.flags, T.here.i, T.here.bad, by simp [Node.view], fun a => ?_, by simp⟩
  show (gAt (paint j.g (tickedCells ++ [(0x7A2, vs)])) a).mem (d.p.ram a) = true
  refine paint_mem (fun t ht => ?_) fun no => ?_
  · rcases List.mem_append.1 ht with ht | ht
    · exact T.cells a t ht
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 ht)
      exact vals
  · rw [T.same a (Bool.eq_false_iff.2 fun h => ?_)]
    · exact fj.glob a
    · obtain ⟨t, ht⟩ := timer_keys a h
      exact no t (List.mem_append_left _ ht)
end

/-! ## One handler run from a title mask -/

def plain : Order := { pinch := fun _ => 0, memo := fun _ => false }

/-- A sweep that starts at the tail ends there. -/
theorem at_tail {u : Node} (pc : u.reg.pc = 0x8178) (bk : back ⟨false, u⟩ = true) :
    Check u 1 plain ∧ ∀ m ∈ results u 1 plain, m = ⟨false, u⟩ := by
  have r : run (ordered plain) 1 u = { todo := [], book := [], ends := [⟨false, u⟩] } := by
    simp [run, Work.scan, Work.schedule, Work.tick, Scan.expand, ordered, plain, titleScan, tail, pc]
  constructor
  · show passes _ _ _ _ = true
    simp only [passes, r, List.isEmpty_nil, List.all_cons, List.all_nil, bk, Bool.and_true]
  · intro m hm
    rw [results, r] at hm
    exact List.mem_singleton.1 hm

/-- The node with the clock as it is. -/
def timed (v p : UInt8) (n : Node) : Node := ⟨n.reg, paint n.g [(0x7A2, .set [v]), (0x77F, .set [p])]⟩

theorem timed_at {v p : UInt8} {n : Node} (size : n.g.size = 0x800) (a : UInt16) :
    gAt (timed v p n).g a = if a = 0x77F then .set [p] else if a = 0x7A2 then .set [v] else gAt n.g a := by
  by_cases h1 : a = 0x77F
  · subst h1; simp [timed, paint, gAt, Array.getD, size]
  by_cases h2 : a = 0x7A2
  · subst h2; simp [timed, paint, gAt, Array.getD, size, Array.getElem_setIfInBounds]
  · have n1 : (0x77F : UInt16).toNat ≠ a.toNat := fun e => h1 (UInt16.toNat_inj.1 e.symm)
    have n2 : (0x7A2 : UInt16).toNat ≠ a.toNat := fun e => h2 (UInt16.toNat_inj.1 e.symm)
    rw [if_neg h1, if_neg h2]
    by_cases d : a.toNat < n.g.size <;> simp_all [timed, paint, gAt, Array.getD, Array.getElem_setIfInBounds]

set_option maxHeartbeats 1000000 in
/-- **One handler run from a title mask.** It ends in a title mask again and the clock has lost at most 1, or in a new game. -/
theorem clock_run {rows news : List Node} {r : Node} (ok : clockOk rows news r = true) {c : Plan.Core} (code : Code cart c.p)
    (al : Aligned c) (fit : Fits r c.p) (time : 22 ≤ clock c.p.ram) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → Code cart d.p ∧ Aligned d ∧
      ((∃ x ∈ rows, Fits x d.p ∧ clock c.p.ram ≤ clock d.p.ram + 1) ∨ ∃ x ∈ news, Fits x d.p) := by
  simp only [clockOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨ent, still⟩, atT⟩, first⟩, second⟩ := ok
  generalize atTimers r = j at atT first second
  simp only [reachesTimers, Bool.and_eq_true, decide_eq_true_eq] at atT
  let U (u : Node) : Prop := ∃ (x : Mark) (v p : UInt8), clockEnd rows news x = true ∧ x.node.reg.pc = 0x8178 ∧
    (gAt x.node.g 0x7A2).mem v = true ∧ (gAt x.node.g 0x77F).mem p = true ∧
    (v ≠ 0 → clock c.p.ram ≤ 21 * v.toNat + slack p + 1) ∧ u = timed v p x.node
  have usable (u : Node) (hu : U u) : u.reg.pc = 0x8178 ∧ back ⟨false, u⟩ = true := by
    obtain ⟨x, v, p, h, pc, _, _, _, rfl⟩ := hu
    simp only [clockEnd, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨bk, _⟩, size⟩, _⟩ := h
    refine ⟨pc, ?_⟩
    have g (a : UInt16) (h1 : a ≠ 0x77F) (h2 : a ≠ 0x7A2) : gAt (timed v p x.node).g a = gAt x.node.g a := by
      rw [timed_at size, if_neg h1, if_neg h2]
    simp only [back, quiet, eqByte, excludes] at bk ⊢
    rw [g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide)]
    exact bk
  have run := in_pieces (R := fun m => U m.node) (U := U) (fuel := 1) (ord := plain)
    (fit.enter ent code al (fit.quiet still)) (fun d b => ?_) fun u hu =>
      ⟨(at_tail (usable u hu).1 (usable u hu).2).1, fun m hm => by
        rw [(at_tail (usable u hu).1 (usable u hu).2).2 m hm]; exact hu⟩
  · refine ⟨run.1, fun n d t => ?_⟩
    obtain ⟨m, ⟨x, v, p, h, pc, hv, hp, le, e⟩, _, code', fit', al'⟩ := run.2 n d t
    simp only [clockEnd, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨_, _⟩, size⟩, h⟩ := h
    rw [e] at fit'
    have at_ (a : UInt16) : (gAt (timed v p x.node).g a).mem (d.p.ram a) = true := fit'.glob a
    have ev : d.p.ram 0x7A2 = v := by simpa [timed_at size, VS.mem] using at_ 0x7A2
    have ep : d.p.ram 0x77F = p := by simpa [timed_at size, VS.mem] using at_ 0x77F
    have f : Fits (entry x.node.g) d.p := by
      refine ⟨fit'.pc, fit'.sp, fit'.a, fit'.x, fit'.y, fit'.p, fit'.i, fit'.bad, by simp [Node.view], fun a => ?_, by simp⟩
      show (gAt x.node.g a).mem (d.p.ram a) = true
      by_cases h1 : a = 0x77F
      · rw [h1, ep]; exact hp
      by_cases h2 : a = 0x7A2
      · rw [h2, ev]; exact hv
      have := at_ a
      rwa [timed_at size, if_neg h1, if_neg h2] at this
    have pick {l : List Node} (h : among l (entry x.node.g) = true) : ∃ y ∈ l, Fits y d.p := by
      obtain ⟨y, hy, s⟩ := List.any_eq_true.1 h
      simp only [inside, Bool.and_eq_true] at s
      exact ⟨y, hy, f.mono s.2⟩
    refine ⟨code', al', ?_⟩
    split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨y, hy, fy⟩ := pick h.2
      refine .inl ⟨y, hy, fy, ?_⟩
      have ne : v ≠ 0 := ev ▸ f.ne h.1
      rw [show clock d.p.ram = 21 * v.toNat + slack p by rw [clock, ev, ep]]
      exact le ne
    · exact .inr (pick h)
  have r0 := b.ram
  -- up to the timers
  refine (Reach.guard (J := fun r => r 0x7A2 = c.p.ram 0x7A2 ∧ r 0x77F = c.p.ram 0x77F) first (fun m h => ?_) (fun t n hc hs k J => ?_)
    b.here.code b.here.nmiOff (b.fits fit.glob) ⟨by rw [r0], by rw [r0]⟩).bind ?_
  · simp only [Bool.and_eq_true] at h; exact h.1.2
  · exact ⟨(writes_step hc hs k _ (by decide)).trans J.1, (writes_step hc hs k _ (by decide)).trans J.2⟩
  rintro e ⟨codeE, offE, J, m, _, hm, fm, _⟩
  simp only [Bool.and_eq_true] at hm
  have fj := fm.mono hm.2
  have same : clock e.p.ram = clock c.p.ram := by rw [clock, clock, J.1, J.2]
  -- the timers
  refine (timers codeE offE (fj.mono atT.2)).bind fun g T => ?_
  have big : 21 ≤ clock g.p.ram := by have := T.time; omega
  have seven : (below 25).mem (g.p.ram 0x7A2) = true := T.cells _ _ (by simp [tickedCells])
  simp only [below, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at seven
  obtain ⟨i, hi, ei⟩ := seven
  have iv : (g.p.ram 0x7A2).toNat = i := by rw [← ei]; simp [UInt8.toNat_ofNat']; omega
  have sl (p : UInt8) : slack p ≤ 20 := by
    unfold slack; split
    · rename_i h; have := UInt8.lt_iff_toNat_lt.1 h; simp at this; omega
    · split <;> omega
  have pos : 1 ≤ i := by
    have := sl (g.p.ram 0x77F)
    rw [clock, iv] at big; omega
  have ft : Fits (ticked j) g.p := T.fits fj (by rw [iv]; exact pos) (by rw [iv]; exact hi)
  -- behind the timers
  refine (Reach.guard (J := fun r => r 0x77F = g.p.ram 0x77F ∧ (r 0x7A2 = g.p.ram 0x7A2 ∨ r 0x7A2 = 24 ∨ r 0x7A2 = 0)) second (fun m h => ?_)
    (fun t n hc hs k J => ?_) T.here.code T.here.nmiOff ft ⟨rfl, .inl rfl⟩).mono ?_
  · simp only [clockEnd, back, Bool.and_eq_true] at h; exact h.1.1.1.2
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at k
    rcases k with k | ⟨k, k'⟩
    · rw [writes_step hc hs k _ (by decide), writes_step hc hs k _ (by decide)]; exact J
    · refine ⟨(writes_step hc hs k _ (by decide)).trans J.1, .inr ?_⟩
      have := puts_step hc hs k'
      simpa [VS.mem, or_comm] using this
  · rintro x ⟨codeX, _, K, m, _, hm, fx, pc⟩
    refine ⟨codeX, timed (x.p.ram 0x7A2) (x.p.ram 0x77F) m.node, ⟨m, _, _, hm, pc, fx.glob _, fx.glob _, fun ne => ?_, rfl⟩, ?_⟩
    · have t := T.time
      rw [same, show clock g.p.ram = 21 * i + slack (g.p.ram 0x77F) by rw [clock, iv]] at t
      rw [K.1]
      rcases K.2 with e | e | e
      · rw [e, iv]; exact t
      · rw [e, show (24 : UInt8).toNat = 24 from rfl]; omega
      · exact absurd e ne
    · refine fx.painted _ fun a t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [VS.mem]

#print axioms clock_run
end Smb.Bound.Sweep
