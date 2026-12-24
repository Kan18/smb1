import Smb.Bound.SweepRoomKeep
import Smb.Bound.SweepRoomPhaseOrder

/-!
# A run followed by two sweeps, and a run without the area clear

`Reach.pair` is `Reach.halt` for two sweeps that stop at the same instructions: the run stops at a mark of each. `Once` is `Ends`
with a test that no instruction is the area clear, and `pieces_once` is `pieces_end` for it: the run is one charge.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Slice Smb.Level Smb.Sim
open Smb.Level.Pipe

variable {δ : Type} [Device δ]

theorem Reach.pair {ord ord' : Order} {stops : List UInt16} {keep keep' : Node → Bool} {fuel fuel' : Nat} {s s' : Node} {post post' : Mark → Bool}
    {J : Ram → Prop}
    (check : passes (halting ord stops keep) fuel s post = true) (still : ∀ m, post m = true → Sweep.quiet m.node.g = true)
    (check' : passes (halting ord' stops keep') fuel' s' post' = true) (hold : Holding keep J)
    {c : Plan.Core} (code : Code cart c.p) (off : c.ctrl &&& 0x80 = 0) (fit : Fits s c.p) (fit' : Fits s' c.p) (init : J c.p.ram) :
    Reach c fun d => Code cart d.p ∧ d.ctrl &&& 0x80 = 0 ∧ J d.p.ram ∧
      ∃ m m', post m = true ∧ Fits m.node d.p ∧ m.node.reg.pc ∈ stops ∧ post' m' = true ∧ Fits m'.node d.p := by
  obtain ⟨I, first, closed⟩ := passes_sound check
  obtain ⟨I', first', closed'⟩ := passes_sound check'
  intro δ _ t e k _
  subst e
  let P (j : Nat) : Prop := (∀ i, i < j → (Plan.Mach.run i t).p.bad = false ∧ pipeSpec.out (Plan.Mach.run i t).p.ram = false ∧
      Instruction t i ∧ ¬ Enables t i ∧ pcAt t i ≠ 0x8178 ∧ pcAt t i ≠ Plan.idlePC) ∧
    Code cart (Plan.Mach.run j t).p ∧ (Plan.Mach.run j t).ctrl &&& 0x80 = 0 ∧ J (Plan.Mach.run j t).p.ram ∧ (∃ b, I b (Plan.Mach.run j t).p) ∧
      ∃ b, I' b (Plan.Mach.run j t).p
  let Q (m : Nat) : Prop := Soft t m ∧ Code cart (Plan.Mach.run m t).p ∧ (Plan.Mach.run m t).ctrl &&& 0x80 = 0 ∧ J (Plan.Mach.run m t).p.ram ∧
    ∃ x x' : Mark, post x = true ∧ Fits x.node (Plan.Mach.run m t).p ∧ x.node.reg.pc ∈ stops ∧ post' x' = true ∧ Fits x'.node (Plan.Mach.run m t).p
  have one (j : Nat) (h : P j) : (Soft t j ∧ pcAt t j ≠ 0x8178 ∧ pcAt t j ≠ Plan.idlePC ∧ P (j + 1)) ∨ Q j := by
    obtain ⟨before, hc, ho, hJ, ⟨b, hb⟩, b', hb'⟩ := h
    have soft (h1 : (Plan.Mach.run j t).p.bad = false) (h2 : pipeSpec.out (Plan.Mach.run j t).p.ram = false) : Soft t j := by
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => (before i hi).2.2⟩
      · rcases Nat.eq_or_lt_of_le hi with rfl | lt
        · exact h1
        · exact (before i lt).1
      · rcases Nat.eq_or_lt_of_le hi with rfl | lt
        · exact h2
        · exact (before i lt).2.1
    rcases closed _ _ hb with mv | ⟨m, _, hm, atStop, hp⟩
    · obtain ⟨n, hs, going, good⟩ := mv.here
      change (gate n && n.reg.pc != 0x90CC && n.reg.pc != 0x8178 && keep n) = true at good
      simp only [gate, allows, Bool.and_eq_true, bne_iff_ne] at good
      obtain ⟨⟨⟨⟨⟨⟨rd, busy⟩, q⟩, _⟩, noClear⟩, noTail⟩, kept⟩ := good
      have a := hs.source [] (fun _ => false)
      have r : rmwOkBox (n.view []) = true := rd
      obtain ⟨code', next, d, hd, _⟩ := mv.next (Plan.Mach.run j t) rfl hc
      have h3 : pcAt t j ≠ 0x8178 := fun e => noTail (hs.pc.symm.trans e)
      have h4 : pcAt t j ≠ Plan.idlePC := fun e => busy (hs.pc.symm.trans e)
      have other : ∃ b, I' b (CPU.step.run (Plan.Mach.run j t)).2.p := by
        rcases closed' _ _ hb' with mv' | ⟨m', _, hm', atStop', _⟩
        · obtain ⟨_, _, d', hd', _⟩ := mv'.next (Plan.Mach.run j t) rfl hc
          exact ⟨d', hd'⟩
        · have e : n.reg.pc = m'.node.reg.pc := hs.pc.symm.trans hm'.2.pc
          have atStop' : stops.contains m'.node.reg.pc = true := atStop'
          have going : stops.contains n.reg.pc = false := going
          rw [e, atStop'] at going; cases going
      refine .inl ⟨soft hs.bad (hs.quiet q), h3, h4, fun i hi => ?_, ?_, ?_, ?_, ⟨d, ?_⟩, ?_⟩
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
      · rw [Slice.run_succ]; exact other
    · have at_ : stops.contains m.node.reg.pc = true := atStop
      refine .inr ⟨soft hm.2.bad (hm.2.quiet (still m hp)), hc, ho, hJ, ?_⟩
      rcases closed' _ _ hb' with mv' | ⟨m', _, hm', _, hp'⟩
      · obtain ⟨n, hs, going, _⟩ := mv'.here
        have going : stops.contains n.reg.pc = false := going
        rw [show n.reg.pc = m.node.reg.pc from hs.pc.symm.trans hm.2.pc, at_] at going; cases going
      · exact ⟨m, m', hp, hm.2, List.contains_iff_mem.1 at_, hp', hm'.2⟩
  have go : ∀ j, j ≤ k → P j ∨ ∃ m, m ≤ k ∧ Q m := by
    intro j
    induction j with
    | zero => exact fun _ => .inl ⟨fun i hi => absurd hi (Nat.not_lt_zero i), code, off, init, ⟨false, first _ fit⟩, false, first' _ fit'⟩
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

/-! ## A run without the area clear -/

/-- `Ends`, by a sweep that does not meet the area clear. -/
def Once (E : Ram → Prop) (e : Plan.Core) : Prop :=
  Code cart e.p ∧ ∃ (ord : Order) (keep : Node → Bool) (fuel : Nat) (u : Node) (post : Mark → Bool) (J : Ram → Prop),
    passes (keeping ord keep) fuel u post = true ∧ (∀ m, post m = true → back m = true) ∧ Holding keep J ∧ Fits u e.p ∧ J e.p.ram ∧
    (∀ (m : Mark) (r : Plain), post m = true → Fits m.node r → J r.ram → E r.ram) ∧ ∀ n, keep n = true → n.reg.pc ≠ 0x90CC

theorem Once.ends {E : Ram → Prop} {e : Plan.Core} (h : Once E e) : Ends E e := by
  obtain ⟨code, ord, keep, fuel, u, post, J, a, b, c, d, f, g, _⟩ := h
  exact ⟨code, ord, keep, fuel, u, post, J, a, b, c, d, f, g⟩

theorem Once.clear {E : Ram → Prop} (t : Plan.Mach δ) (h : Once E t.core) (k : Nat) (hin : t.Inside k) : ∀ i, i ≤ k → pcAt t i ≠ 0x90CC := by
  obtain ⟨code, ord, keep, fuel, u, post, J, check, bk, _, fit, _, _, no⟩ := h
  obtain ⟨I, first, closed⟩ := passes_sound check
  have reach : ∀ j, Before t j → Code cart (Plan.Mach.run j t).p ∧ ∃ e, I e (Plan.Mach.run j t).p := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨code, false, first t.p fit⟩
    | succ j ih =>
      intro before
      obtain ⟨hc, e, he⟩ := ih fun k hk => before k (by omega)
      rcases closed _ _ he with mv | ⟨m, _, hm, end_, _⟩
      · obtain ⟨newcode, _, d, next, _⟩ := mv.next (Plan.Mach.run j t) rfl hc
        rw [Slice.run_succ]
        exact ⟨newcode, d, next⟩
      · exact (before j (by omega) (hm.2.pc.trans (beq_iff_eq.mp end_))).elim
  have free (j : Nat) (b : Before t j) : pcAt t j ≠ 0x90CC := by
    obtain ⟨_, e, he⟩ := reach j b
    intro pc
    rcases closed _ _ he with mv | ⟨x, _, hx, end_, _⟩
    · obtain ⟨n, hs, _, good⟩ := mv.here
      change (gate n && keep n) = true at good
      exact no n (Bool.and_eq_true_iff.1 good).2 (hs.pc.symm.trans pc)
    · exact absurd (pc.symm.trans (hx.2.pc.trans (beq_iff_eq.mp end_))) (by decide)
  intro i hi
  by_cases hit : ∃ j, j ≤ i ∧ pcAt t j = 0x8178
  · obtain ⟨m, hm, pc, before⟩ := first_hit i hit
    obtain ⟨hc, e, he⟩ := reach m before
    rcases closed _ _ he with mv | ⟨x, _, hx, _, hp⟩
    · obtain ⟨n, hs, stop, _⟩ := mv.here
      have yes : (keeping ord keep).stop n = true := beq_iff_eq.mpr (hs.pc.symm.trans pc)
      exact absurd yes (by simp [stop])
    obtain ⟨pre, _⟩ := tail_resume (Plan.Mach.run m t) hc pc hx.2 (bk x hp)
    obtain ⟨_, p1, p2, p3, p4, p5, _⟩ := tail_run _ pre
    have returned : pcAt t (m + 5) = Plan.idlePC := by rw [pcAt, mach_run_add]; exact p5
    have bound : k ≤ m + 5 := Nat.le_of_not_lt fun hk => hin _ hk returned
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    intro bad
    rw [pcAt, mach_run_add] at bad
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (pre.pc.symm.trans bad) (by decide)
    · exact absurd (p1.symm.trans bad) (by decide)
    · exact absurd (p2.symm.trans bad) (by decide)
    · exact absurd (p3.symm.trans bad) (by decide)
    · exact absurd (p4.symm.trans bad) (by decide)
    · exact absurd (p5.symm.trans bad) (by decide)
  · exact free i fun j hj e => hit ⟨j, by omega, e⟩

/-- **A handler run in pieces that does not clear the area** is one charge. -/
theorem pieces_once {E : Ram → Prop} {c : Plan.Core} (h : Enter c) (body : ∀ d, Begun c.p.ram d → Reach d (Once E)) {n : Nat} {d : Plan.Core}
    (tick : Tick pipeSpec c n d) : n = 1 ∧ E d.p.ram := by
  refine ⟨?_, pieces_end h (fun d b => (body d b).mono fun _ => Once.ends) tick⟩
  obtain ⟨δ, _, t, k, rfl, ⟨hin, done⟩, cl, rfl, cost⟩ := tick
  rcases cost with e | ⟨_, j, hj, pc, _⟩
  · exact e.1
  exfalso
  have pro := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t h.code h.pc h.sp h.bad h.i h.ctrl (fun _ _ => rfl) trivial
  rcases Nat.lt_or_ge j 5 with lt | ge
  · have : proPC j = 0x90CC := (pro.pc j lt).symm.trans pc
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ge
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans ge hj)
  have begun : Begun t.core.p.ram (Plan.Mach.run 5 t).core :=
    ⟨pro.stage.here, pro.ram 5 (by omega), Play.prologue_flags t h.code pro h.flags⟩
  have pc : pcAt (Plan.Mach.run 5 t) i = 0x90CC := by rw [← pcAt_add]; exact pc
  rcases body _ begun δ (Plan.Mach.run 5 t) rfl l (clean_add cl) with ⟨_, _, b⟩ | ⟨m, hm, s, e⟩
  · exact b (by rw [← pcAt_add]; exact done)
  · rcases Nat.lt_or_ge i m with lt | ge
    · exact (s.step i lt).1.noClear pc
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ge
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hm
    refine Once.clear (Plan.Mach.run m (Plan.Mach.run 5 t)) e y (fun z hz w => hin (5 + (m + z)) (by omega) ?_) x (by omega) ?_
    · show pcAt t (5 + (m + z)) = _
      rw [pcAt_add, pcAt_add]; exact w
    · rw [← pcAt_add]; exact pc

end Smb.Bound.Sweep
