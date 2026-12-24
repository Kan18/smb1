import Smb.Bound.SweepRoomKeepOrder
import Smb.Bound.SweepClock
import Smb.Level.Play.Digits

/-!
# A handler run that keeps something

`Reach.halt` is `Reach.guard` with several places to stop. `Ends E e`: from `e` a sweep to the tail passes, and the RAM at the end
is in `E`; the area clear may be on the way. `pieces_end` joins the two, as `in_pieces`. `taking` is the stretch that takes one
off the game timer.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Slice Smb.Level Smb.Sim
open Smb.Level.Pipe

variable {δ : Type} [Device δ]

/-- Every step from a state of a `keep` node preserves `J`. -/
def Holding (keep : Node → Bool) (J : Ram → Prop) : Prop :=
  ∀ {δ : Type} [Device δ] (t : Plan.Mach δ) (n : Node), Code cart t.p → Fits n t.p → keep n = true → J t.p.ram → J (CPU.step.run t).2.p.ram

theorem holding_writes {f : UInt16 → Bool} (r : Ram) : Holding (writesIn f) fun r' => ∀ a, f a = false → r' a = r a :=
  fun _ _ hc hs k J a ha => (writes_step hc hs k a ha).trans (J a ha)

theorem Reach.here {c : Plan.Core} {Q : Plan.Core → Prop} (bad : c.p.bad = false) (q : pipeSpec.out c.p.ram = false) (h : Q c) : Reach c Q := by
  intro δ _ t e k _
  subst e
  refine .inr ⟨0, Nat.zero_le k, ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩, h⟩
  · rw [Nat.le_zero.1 hj]; exact bad
  · rw [Nat.le_zero.1 hj]; exact q

/-- `Reach.guard` with several places to stop. -/
theorem Reach.halt {ord : Order} {stops : List UInt16} {keep : Node → Bool} {fuel : Nat} {s : Node} {post : Mark → Bool} {J : Ram → Prop}
    (check : passes (halting ord stops keep) fuel s post = true) (still : ∀ m, post m = true → Sweep.quiet m.node.g = true)
    (hold : Holding keep J)
    {c : Plan.Core} (code : Code cart c.p) (off : c.ctrl &&& 0x80 = 0) (fit : Fits s c.p) (init : J c.p.ram) :
    Reach c fun d => Code cart d.p ∧ d.ctrl &&& 0x80 = 0 ∧ J d.p.ram ∧ ∃ m, post m = true ∧ Fits m.node d.p ∧ m.node.reg.pc ∈ stops := by
  obtain ⟨I, first, closed⟩ := passes_sound check
  intro δ _ t e k _
  subst e
  let P (j : Nat) : Prop := (∀ i, i < j → (Plan.Mach.run i t).p.bad = false ∧ pipeSpec.out (Plan.Mach.run i t).p.ram = false ∧
      Instruction t i ∧ ¬ Enables t i ∧ pcAt t i ≠ 0x8178 ∧ pcAt t i ≠ Plan.idlePC) ∧
    Code cart (Plan.Mach.run j t).p ∧ (Plan.Mach.run j t).ctrl &&& 0x80 = 0 ∧ J (Plan.Mach.run j t).p.ram ∧ ∃ b, I b (Plan.Mach.run j t).p
  let Q (m : Nat) : Prop := Soft t m ∧ Code cart (Plan.Mach.run m t).p ∧ (Plan.Mach.run m t).ctrl &&& 0x80 = 0 ∧ J (Plan.Mach.run m t).p.ram ∧
    ∃ x : Mark, post x = true ∧ Fits x.node (Plan.Mach.run m t).p ∧ x.node.reg.pc ∈ stops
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
    rcases closed _ _ hb with mv | ⟨m, _, hm, atStop, hp⟩
    · obtain ⟨n, hs, _, good⟩ := mv.here
      change (gate n && n.reg.pc != 0x90CC && n.reg.pc != 0x8178 && keep n) = true at good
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
    · refine .inr ⟨soft hm.2.bad (hm.2.quiet (still m hp)), hc, ho, hJ, m, hp, hm.2, ?_⟩
      exact List.contains_iff_mem.1 atStop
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

/-! ## To the end of the run -/

/-- From `e` a sweep to the tail passes, and it ends with a RAM in `E`. -/
def Ends (E : Ram → Prop) (e : Plan.Core) : Prop :=
  Code cart e.p ∧ ∃ (ord : Order) (keep : Node → Bool) (fuel : Nat) (u : Node) (post : Mark → Bool) (J : Ram → Prop),
    passes (keeping ord keep) fuel u post = true ∧ (∀ m, post m = true → back m = true) ∧ Holding keep J ∧ Fits u e.p ∧ J e.p.ram ∧
    ∀ (m : Mark) (r : Plain), post m = true → Fits m.node r → J r.ram → E r.ram

theorem ends_at {E : Ram → Prop} {e : Plan.Core} {n : Node} (code : Code cart e.p) (fit : Fits n e.p) (pc : n.reg.pc = 0x8178)
    (bk : back ⟨false, n⟩ = true) (h : E e.p.ram) : Ends E e := by
  refine ⟨code, plain, fun _ => false, 1, n, back, (· = e.p.ram), ?_, fun _ h => h, fun _ _ _ _ k => Bool.noConfusion k, fit, rfl, fun _ _ _ _ e => e ▸ h⟩
  have r : run (keeping plain fun _ => false) 1 n = { todo := [], book := [], ends := [⟨false, n⟩] } := by
    simp [run, Work.scan, Work.schedule, Work.tick, Scan.expand, keeping, ordered, plain, titleScan, tail, pc]
  simp only [passes, r, List.isEmpty_nil, List.all_cons, List.all_nil, bk, Bool.and_true]

theorem Ends.run {E : Ram → Prop} (t : Plan.Mach δ) (h : Ends E t.core) (k : Nat) (hin : t.Inside k) (done : pcAt t k = Plan.idlePC) :
    E (enterCore (Plan.Mach.run k t).core).p.ram := by
  obtain ⟨code, ord, keep, fuel, u, post, J, check, bk, hold, fit, init, fin⟩ := h
  obtain ⟨I, first, closed⟩ := passes_sound check
  have reach : ∀ j, Before t j → Code cart (Plan.Mach.run j t).p ∧ J (Plan.Mach.run j t).p.ram ∧ ∃ e, I e (Plan.Mach.run j t).p := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨code, init, false, first t.p fit⟩
    | succ j ih =>
      intro before
      obtain ⟨hc, hJ, e, he⟩ := ih fun k hk => before k (by omega)
      rcases closed _ _ he with mv | ⟨m, _, hm, end_, _⟩
      · obtain ⟨n, hs, _, good⟩ := mv.here
        change (gate n && keep n) = true at good
        obtain ⟨newcode, _, d, next, _⟩ := mv.next (Plan.Mach.run j t) rfl hc
        rw [Slice.run_succ]
        exact ⟨newcode, hold _ n hc hs (Bool.and_eq_true_iff.1 good).2 hJ, d, next⟩
      · exact (before j (by omega) (hm.2.pc.trans (beq_iff_eq.mp end_))).elim
  by_cases hit : ∃ j, j ≤ k ∧ pcAt t j = 0x8178
  · obtain ⟨m, hm, pc, before⟩ := first_hit k hit
    obtain ⟨hc, hJ, e, he⟩ := reach m before
    rcases closed _ _ he with mv | ⟨x, _, hx, _, hp⟩
    · obtain ⟨n, hs, stop, _⟩ := mv.here
      have yes : (keeping ord keep).stop n = true := beq_iff_eq.mpr (hs.pc.symm.trans pc)
      exact absurd yes (by simp [stop])
    obtain ⟨pre, _, _, ram, _⟩ := tail_resume (Plan.Mach.run m t) hc pc hx.2 (bk x hp)
    obtain ⟨_, p1, p2, p3, p4, p5, _⟩ := tail_run _ pre
    have returned : pcAt t (m + 5) = Plan.idlePC := by rw [pcAt, mach_run_add]; exact p5
    have bound : k ≤ m + 5 := Nat.le_of_not_lt fun hk => hin _ hk returned
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hd : d = 5 := by
      rw [pcAt, mach_run_add] at done
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (pre.pc.symm.trans done) (by decide)
      · exact absurd (p1.symm.trans done) (by decide)
      · exact absurd (p2.symm.trans done) (by decide)
      · exact absurd (p3.symm.trans done) (by decide)
      · exact absurd (p4.symm.trans done) (by decide)
      · rfl
    subst hd
    rw [mach_run_add, ram]
    exact fin x _ hp hx.2 hJ
  · have before : ∀ j, j ≤ k → pcAt t j ≠ 0x8178 := fun j hj e => hit ⟨j, hj, e⟩
    obtain ⟨hc, _, e, he⟩ := reach k fun j hj => before j (by omega)
    rcases closed _ _ he with mv | ⟨x, _, hx, end_, _⟩
    · obtain ⟨n, hs, _, good⟩ := mv.here
      change (gate n && keep n) = true at good
      simp only [gate, allows, Bool.and_eq_true, bne_iff_ne] at good
      exact (good.1.1.1.2 (hs.pc.symm.trans done)).elim
    · exact (before k (Nat.le_refl k) (hx.2.pc.trans (beq_iff_eq.mp end_))).elim

/-- **A handler run in pieces, and what it leaves.** -/
theorem pieces_end {E : Ram → Prop} {c : Plan.Core} (h : Enter c) (body : ∀ d, Begun c.p.ram d → Reach d (Ends E)) {n : Nat} {d : Plan.Core}
    (tick : Tick pipeSpec c n d) : E d.p.ram := by
  obtain ⟨δ, _, t, k, rfl, ⟨hin, done⟩, cl, rfl, _⟩ := tick
  have pro := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t h.code h.pc h.sp h.bad h.i h.ctrl (fun _ _ => rfl) trivial
  rcases Nat.lt_or_ge k 5 with lt | ge
  · have : proPC k = Plan.idlePC := (pro.pc k lt).symm.trans done
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ge
  have begun : Begun t.core.p.ram (Plan.Mach.run 5 t).core :=
    ⟨pro.stage.here, pro.ram 5 (by omega), Play.prologue_flags t h.code pro h.flags⟩
  rcases body _ begun δ (Plan.Mach.run 5 t) rfl j (clean_add cl) with ⟨_, _, b⟩ | ⟨m, hm, _, e⟩
  · exact (b (by rw [← pcAt_add]; exact done)).elim
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
  have := e.run (Plan.Mach.run m (Plan.Mach.run 5 t)) i (fun x hx y => hin (5 + (m + x)) (by omega) (by
    show pcAt t (5 + (m + x)) = _
    rw [pcAt_add, pcAt_add]; exact y))
    (by rw [← pcAt_add, ← pcAt_add]; exact done)
  rwa [mach_run_add, mach_run_add]

#print axioms pieces_end
end Smb.Bound.Sweep
