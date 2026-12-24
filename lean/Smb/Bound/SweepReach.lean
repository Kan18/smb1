import Smb.Bound.SweepOrbit
import Smb.Bound.SweepReloadOrder
import Smb.Level.Play.Handler

/-!
# A handler run in pieces of different kinds

`handlerWith` needs one sweep from `$8082` to the tail. Here the run may start with other pieces: a sweep up to a given
instruction, or a segment (`Thru`) proved with the box solver or by hand. `Reach c Q` is such a piece. `whole` then gives
for the whole run what `handlerWith` gives for one sweep.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Slice Smb.Level Smb.Sim
open Smb.Level.Pipe

variable {δ : Type} [Device δ]

/-- The first `k` instructions are regular, do not turn interrupts on, do not clear the area, and the tail has not begun. -/
structure Soft (t : Plan.Mach δ) (k : Nat) : Prop where
  bad : ∀ j, j ≤ k → (Plan.Mach.run j t).p.bad = false
  quiet : ∀ j, j ≤ k → pipeSpec.out (Plan.Mach.run j t).p.ram = false
  step : ∀ j, j < k → Instruction t j ∧ ¬ Enables t j ∧ pcAt t j ≠ 0x8178 ∧ pcAt t j ≠ Plan.idlePC

/-- From `c`, with any device, a clean run is regular until it reaches `Q`. -/
def Reach (c : Plan.Core) (Q : Plan.Core → Prop) : Prop :=
  ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), t.core = c → ∀ k, pipeSpec.Clean t k →
    (Soft t k ∧ pcAt t k ≠ 0x8178 ∧ pcAt t k ≠ Plan.idlePC) ∨ ∃ m, m ≤ k ∧ Soft t m ∧ Q (Plan.Mach.run m t).core

theorem enables_shift (t : Plan.Mach δ) (n j : Nat) : Enables (Plan.Mach.run n t) j ↔ Enables t (n + j) := by
  simp only [Enables, nmiOn, Nat.add_assoc, ← mach_run_add]

theorem Soft.add {t : Plan.Mach δ} {m k : Nat} (h : Soft t m) (h' : Soft (Plan.Mach.run m t) k) : Soft t (m + k) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rcases Nat.lt_or_ge j m with lt | ge
    · exact h.bad j (by omega)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ge
      rw [mach_run_add]; exact h'.bad d (by omega)
  · rcases Nat.lt_or_ge j m with lt | ge
    · exact h.quiet j (by omega)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ge
      rw [mach_run_add]; exact h'.quiet d (by omega)
  · rcases Nat.lt_or_ge j m with lt | ge
    · exact h.step j lt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ge
      obtain ⟨a, b, c, e⟩ := h'.step d (by omega)
      exact ⟨(Instruction.shift t m d).1 a, fun x => b ((enables_shift t m d).2 x), by rw [pcAt_add]; exact c, by rw [pcAt_add]; exact e⟩

namespace Reach
variable {c : Plan.Core} {Q R : Plan.Core → Prop}

theorem bind (h : Reach c Q) (g : ∀ d, Q d → Reach d R) : Reach c R := by
  intro δ _ t e k hk
  rcases h δ t e k hk with h | ⟨m, hm, sm, q⟩
  · exact .inl h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rcases g _ q δ (Plan.Mach.run m t) rfl d (clean_add hk) with ⟨s, a, b⟩ | ⟨n, hn, s, r⟩
  · exact .inl ⟨sm.add s, by rw [pcAt_add]; exact a, by rw [pcAt_add]; exact b⟩
  · exact .inr ⟨m + n, by omega, sm.add s, by rw [mach_run_add]; exact r⟩

theorem mono (h : Reach c Q) (g : ∀ d, Q d → R d) : Reach c R := by
  intro δ _ t e k hk
  exact (h δ t e k hk).imp_right fun ⟨m, hm, s, q⟩ => ⟨m, hm, s, g _ q⟩

theorem of_thru {V : List UInt16} (h : Thru pipeSpec V c Q) : Reach c Q := by
  have lift {δ : Type} [Device δ] {t : Plan.Mach δ} {k : Nat} (s : Sound pipeSpec V t k) : Soft t k :=
    ⟨s.bad, s.quiet, fun j hj => by
      obtain ⟨a, b, r, n⟩ := s.good j hj
      exact ⟨⟨a, b, r⟩, fun e => Bool.noConfusion (n.symm.trans e.2), (s.before j hj).1, (s.before j hj).2.1⟩⟩
  intro δ _ t e k hk
  exact (h δ t e k hk).imp (fun ⟨s, a⟩ => ⟨lift s, a⟩) fun ⟨m, hm, s, q⟩ => ⟨m, hm, lift s, q⟩

end Reach

/-- Where a sweep up to `stop` can end. -/
def cuts (ord : Order) (stop : UInt16) (fuel : Nat) (s : Node) : List Mark := (run (upto ord stop) fuel s).ends

/-- **A sweep up to a given instruction is a piece.** -/
theorem Reach.sweep {ord : Order} {stop : UInt16} {fuel : Nat} {s : Node} {post : Mark → Bool}
    (check : passes (upto ord stop) fuel s post = true) (still : ∀ m, post m = true → Sweep.quiet m.node.g = true)
    {c : Plan.Core} (code : Code cart c.p) (off : c.ctrl &&& 0x80 = 0) (fit : Fits s c.p) :
    Reach c fun d => Code cart d.p ∧ d.ctrl &&& 0x80 = 0 ∧ ∃ m ∈ cuts ord stop fuel s, post m = true ∧ Fits m.node d.p := by
  obtain ⟨I, first, closed⟩ := passes_sound check
  intro δ _ t e k _
  subst e
  let P (j : Nat) : Prop := (∀ i, i < j → (Plan.Mach.run i t).p.bad = false ∧ pipeSpec.out (Plan.Mach.run i t).p.ram = false ∧
      Instruction t i ∧ ¬ Enables t i ∧ pcAt t i ≠ 0x8178 ∧ pcAt t i ≠ Plan.idlePC) ∧
    Code cart (Plan.Mach.run j t).p ∧ (Plan.Mach.run j t).ctrl &&& 0x80 = 0 ∧ ∃ b, I b (Plan.Mach.run j t).p
  let Q (m : Nat) : Prop := Soft t m ∧ Code cart (Plan.Mach.run m t).p ∧ (Plan.Mach.run m t).ctrl &&& 0x80 = 0 ∧
    ∃ x ∈ cuts ord stop fuel s, post x = true ∧ Fits x.node (Plan.Mach.run m t).p
  have one (j : Nat) (h : P j) : (Soft t j ∧ pcAt t j ≠ 0x8178 ∧ pcAt t j ≠ Plan.idlePC ∧ P (j + 1)) ∨ Q j := by
    obtain ⟨before, hc, ho, b, hb⟩ := h
    have soft (h1 : (Plan.Mach.run j t).p.bad = false) (h2 : pipeSpec.out (Plan.Mach.run j t).p.ram = false) : Soft t j := by
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => (before i hi).2.2⟩
      · rcases Nat.eq_or_lt_of_le hi with rfl | lt
        · exact h1
        · exact (before i lt).1
      · rcases Nat.eq_or_lt_of_le hi with rfl | lt
        · exact h2
        · exact (before i lt).2.1
    rcases closed _ _ hb with mv | ⟨m, mem, hm, _, hp⟩
    · obtain ⟨n, hs, _, good⟩ := mv.here
      change (gate n && n.reg.pc != 0x90CC && n.reg.pc != 0x8178) = true at good
      simp only [gate, allows, Bool.and_eq_true, bne_iff_ne] at good
      obtain ⟨⟨⟨⟨⟨rd, busy⟩, q⟩, _⟩, noClear⟩, noTail⟩ := good
      have a := hs.source [] (fun _ => false)
      have r : rmwOkBox (n.view []) = true := rd
      obtain ⟨code', next, d, hd, _⟩ := mv.next (Plan.Mach.run j t) rfl hc
      have h3 : pcAt t j ≠ 0x8178 := fun e => noTail (hs.pc.symm.trans e)
      have h4 : pcAt t j ≠ Plan.idlePC := fun e => busy (hs.pc.symm.trans e)
      refine .inl ⟨soft hs.bad (hs.quiet q), h3, h4, fun i hi => ?_, ?_, ?_, d, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with lt | rfl
        · exact before i lt
        · refine ⟨hs.bad, hs.quiet q, ⟨pc_of_box a r, fun e => noClear (hs.pc.symm.trans e), not_rmw_of_box hc a r⟩, not_enables ?_, h3, h4⟩
          rw [Slice.run_succ]; exact next
      · rw [Slice.run_succ]; exact code'
      · rw [Slice.run_succ]
        rcases next with e | e
        · rw [e]; exact ho
        · exact e
      · rw [Slice.run_succ]; exact hd
    · exact .inr ⟨soft hm.2.bad (hm.2.quiet (still m hp)), hc, ho, m, mem, hp, hm.2⟩
  have go : ∀ j, j ≤ k → P j ∨ ∃ m, m ≤ k ∧ Q m := by
    intro j
    induction j with
    | zero => exact fun _ => .inl ⟨fun i hi => absurd hi (Nat.not_lt_zero i), code, off, false, first _ fit⟩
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

/-! ## The whole run -/

/-- What `Reg` and the cost of the area clear need of an instruction. The first five are the prologue. -/
structure Step (t : Plan.Mach δ) (i : Nat) : Prop where
  rom : 0x8000 ≤ pcAt t i
  rmw : ¬ RmwCtrl t i
  ctrl : 5 ≤ i → ¬ Enables t i
  site : ClearCall t i → 5 ≤ i ∧ Site (Plan.Mach.run i t).p

/-- The run up to instruction `j`, before the tail or at its start. There the state fits a mark in `R`. -/
structure Given (R : Mark → Prop) (t : Plan.Mach δ) (j : Nat) : Prop where
  safe : (Plan.Mach.run j t).p.bad = false
  quiet : pipeSpec.out (Plan.Mach.run j t).p.ram = false
  busy : pcAt t j ≠ Plan.idlePC
  steps : ∀ i, i < j → Step t i
  atTail : pcAt t j = 0x8178 → Code cart (Plan.Mach.run j t).p ∧ ∃ m, R m ∧ Fits m.node (Plan.Mach.run j t).p ∧
    back m = true ∧ (m.seen = true → t.Clears j)

/-- The state after a whole run: it fits the entry of a mark in `R`. -/
structure Back (R : Mark → Prop) (t : Plan.Mach δ) (k : Nat) (m : Mark) : Prop where
  mem : R m
  price : m.seen = true → t.Clears k
  code : Code cart (enterCore (Plan.Mach.run k t).core).p
  fit : Fits (entry m.node.g) (enterCore (Plan.Mach.run k t).core).p
  aligned : Aligned (enterCore (Plan.Mach.run k t).core)

/-- From the pieces to the return. Adapted from `handlerWith`. -/
theorem whole {R : Mark → Prop} (t : Plan.Mach δ) (pre : ∀ j, pipeSpec.Clean t j → Before t j → Given R t j) (k : Nat)
    (hin : t.Inside k) (clean : pipeSpec.Clean t k) :
    (Plan.Mach.run k t).p.bad = false ∧ pipeSpec.out (Plan.Mach.run k t).p.ram = false ∧
    RegPc δ t k ∧ (pcAt t k = Plan.idlePC → ∃ m, Back R t k m) := by
  by_cases hit : ∃ j, j ≤ k ∧ pcAt t j = 0x8178
  · obtain ⟨m, hm, pc, first⟩ := first_hit k hit
    have initial := pre m (clean_le clean hm) first
    have below := initial.steps
    obtain ⟨code, out, member, atEnd, bk, paid⟩ := initial.atTail pc
    obtain ⟨tailPre, code', fit', ram, aligned⟩ := tail_resume (Plan.Mach.run m t) code pc atEnd bk
    obtain ⟨instr, _, ret⟩ := tail_instructions _ tailPre code
    obtain ⟨safe, p1, p2, p3, p4, _⟩ := tail_run _ tailPre
    have returned : pcAt t (m + 5) = Plan.idlePC := by
      rw [pcAt, mach_run_add]; exact ret
    have bound : k ≤ m + 5 := Nat.le_of_not_lt fun hk => hin _ hk returned
    have after (j : Nat) (hj : m ≤ j) (hl : j < k) : Instruction t j ∧ (Enables t j → j = m + 3) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      obtain ⟨ins, en⟩ := instr d (by omega)
      exact ⟨(Instruction.shift t m d).mp ins, fun a => by rw [en ((enables_shift t m d).2 a)]⟩
    have ok : RegPc δ t k := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro j h5 hj e
        rcases Nat.lt_or_ge j m with b | a
        · exact ((below j b).ctrl h5 e).elim
        · rw [(after j a hj).2 e]
          exact ⟨by omega, by simpa using pc, fun _ => returned⟩
      · intro i j lt hj call e
        have ilt : i < m := Nat.lt_of_not_ge fun ge => (after i ge (by omega)).1.noClear call.1
        obtain ⟨d, di, dm, cyc⟩ := paid_cycles t ilt call ((below i ilt).site call).2 pc
        have : m ≤ j := Nat.le_of_not_lt fun b => (below j b).ctrl (by have := ((below i ilt).site call).1; omega) e
        have := (after j this hj).2 e
        exact ⟨d, di, by omega, cyc⟩
      · intro j hj
        rcases Nat.lt_or_ge j m with b | a
        · exact (below j b).rmw
        · exact (after j a hj).1.noRmw
      · intro j hj
        rcases Nat.lt_or_ge j m with b | a
        · exact (below j b).rom
        · exact (after j a hj).1.rom
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨bad, keep, _⟩ := safe d (by omega)
    refine ⟨by rw [mach_run_add]; exact bad, by rw [mach_run_add, keep]; exact initial.quiet, ok, ?_⟩
    intro done
    have hd : d = 5 := by
      rw [pcAt, mach_run_add] at done
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (tailPre.pc.symm.trans done) (by decide)
      · exact absurd (p1.symm.trans done) (by decide)
      · exact absurd (p2.symm.trans done) (by decide)
      · exact absurd (p3.symm.trans done) (by decide)
      · exact absurd (p4.symm.trans done) (by decide)
      · rfl
    subst d
    refine ⟨out, member, fun h => ?_, ?_, ?_, ?_⟩
    · obtain ⟨i, hi, z⟩ := paid h
      exact ⟨i, by omega, z⟩
    · rw [mach_run_add]; exact code'
    · rw [mach_run_add]; exact fit'
    · rw [mach_run_add]; exact aligned
  · have before (j) (hj : j ≤ k) : pcAt t j ≠ 0x8178 := fun pc => hit ⟨j, hj, pc⟩
    have g := pre k clean fun i hi => before i (by omega)
    exact ⟨g.safe, g.quiet, ⟨⟨fun j h5 h e => ((g.steps j h).ctrl h5 e).elim, fun i j lt h call e =>
      ((g.steps j h).ctrl (by have := ((g.steps i (by omega)).site call).1; omega) e).elim,
      fun j h => (g.steps j h).rmw⟩, fun j h => (g.steps j h).rom⟩, fun pc => (g.busy pc).elim⟩

/-- The state behind the prologue of a handler run that starts with RAM `r`. -/
structure Begun (r : Ram) (d : Plan.Core) : Prop where
  here : At 0x808F 0xFC d
  ram : d.p.ram = r
  flags : d.p.regs.p &&& 0x3C = 0x24

/-- The state at the start of a handler run, as far as the prologue is concerned. -/
structure Enter (c : Plan.Core) : Prop where
  pc : c.p.regs.pc = 0x8082
  sp : c.p.regs.s = 0xFC
  bad : c.p.bad = false
  i : c.p.regs.p &&& 4 ≠ 0
  code : Code cart c.p
  ctrl : c.p.ram 0x778 < 0x80
  flags : c.p.regs.p &&& 0x3C = 0x24
  quiet : pipeSpec.out c.p.ram = false

/-- **A handler run in pieces.** After the prologue the pieces lead to a state that fits a node in `U`. From each of these
a sweep to the tail passes, and its marks are in `R`. -/
theorem in_pieces {R : Mark → Prop} {U : Node → Prop} {fuel : Nat} {ord : Order} {c : Plan.Core} (h : Enter c)
    (body : ∀ d, Begun c.p.ram d → Reach d fun e => Code cart e.p ∧ ∃ u, U u ∧ Fits u e.p)
    (last : ∀ u, U u → Check u fuel ord ∧ ∀ m ∈ results u fuel ord, R m) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d →
      ∃ m, R m ∧ (m.seen = true → n = 2) ∧ Code cart d.p ∧ Fits (entry m.node.g) d.p ∧ Aligned d := by
  have pre {δ : Type} [Device δ] (t : Plan.Mach δ) (ht : t.core = c) (j : Nat) (cl : pipeSpec.Clean t j) (before : Before t j) :
      Given R t j := by
    subst ht
    have pro := EntryPrologue.«prefix» (I := fun _ => True) (r := t.p.ram) t h.code h.pc h.sp h.bad h.i h.ctrl (fun _ _ => rfl) trivial
    have early : ∀ i, i < 5 → Step t i := fun i hi =>
      ⟨(pro.instr i hi).1, (pro.instr i hi).2.2.1, fun h5 => by omega, fun e => ((pro.instr i hi).2.1 e.1).elim⟩
    have quiet5 (i : Nat) (hi : i ≤ 5) : pipeSpec.out (Plan.Mach.run i t).p.ram = false := by rw [pro.ram i hi]; exact h.quiet
    rcases Nat.lt_or_ge j 5 with lt | ge
    · refine ⟨pro.bad j (by omega), quiet5 j (by omega), (pro.instr j lt).2.2.2, fun i hi => early i (by omega), fun e => ?_⟩
      have : proPC j = 0x8178 := (pro.pc j lt).symm.trans e
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ge
    have begun : Begun t.core.p.ram (Plan.Mach.run 5 t).core :=
      ⟨pro.stage.here, pro.ram 5 (by omega), Play.prologue_flags t h.code pro h.flags⟩
    have soft {n : Nat} (s : Soft (Plan.Mach.run 5 t) n) (i : Nat) (hi : i < 5 + n) : Step t i := by
      rcases Nat.lt_or_ge i 5 with l | g
      · exact early i l
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le g
        obtain ⟨a, b, _, _⟩ := s.step e (by omega)
        have a := (Instruction.shift t 5 e).1 a
        exact ⟨a.rom, a.noRmw, fun _ x => b ((enables_shift t 5 e).2 x), fun x => (a.noClear x.1).elim⟩
    rcases body _ begun δ (Plan.Mach.run 5 t) rfl d (clean_add cl) with ⟨s, a, b⟩ | ⟨n, hn, s, code, u, hu, fit⟩
    · exact ⟨by rw [mach_run_add]; exact s.bad d (Nat.le_refl d), by rw [mach_run_add]; exact s.quiet d (Nat.le_refl d),
        by rw [pcAt_add]; exact b, soft s, fun e => (a (by rw [← pcAt_add]; exact e)).elim⟩
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨chk, good⟩ := last u hu
    have join (i : Nat) : Plan.Mach.run i (Plan.Mach.run n (Plan.Mach.run 5 t)) = Plan.Mach.run (5 + (n + i)) t := by
      rw [mach_run_add, mach_run_add]
    have joinPc (i : Nat) : pcAt (Plan.Mach.run n (Plan.Mach.run 5 t)) i = pcAt t (5 + (n + i)) := by
      unfold pcAt; rw [join]
    have pre := prefix_of_check chk (Plan.Mach.run n (Plan.Mach.run 5 t)) code fit
    have at_ := pre e fun i hi => by rw [joinPc]; exact before _ (by omega)
    have moved (i : Nat) (hi : i < e) : Step t (5 + (n + i)) := by
      have l := (pre i fun q hq => by rw [joinPc]; exact before _ (by omega)).early (by rw [joinPc]; exact before _ (by omega))
      refine ⟨by rw [← joinPc]; exact l.rom, ?_, fun _ x => l.ctrl ?_, fun x => ⟨by omega, ?_⟩⟩
      · have := l.rmw
        simpa only [RmwCtrl, join] using this
      · rw [enables_shift, enables_shift]; exact x
      · rw [← join]; exact l.site ⟨by rw [joinPc]; exact x.1, by rw [join]; exact x.2⟩
    refine ⟨by rw [← join]; exact at_.safe, by rw [← join]; exact at_.quiet, by rw [← joinPc]; exact at_.busy, fun i hi => ?_, fun x => ?_⟩
    · rcases Nat.lt_or_ge i (5 + n) with l | g
      · exact soft s i l
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le g
        rw [Nat.add_assoc]; exact moved q (by omega)
    · obtain ⟨m, mem, hm, bk, paid⟩ := at_.atTail (by rw [joinPc]; exact x)
      refine ⟨by rw [← join]; exact at_.code, m, good m mem, by rw [← join]; exact hm, bk, fun h => ?_⟩
      obtain ⟨i, hi, y⟩ := paid h
      exact ⟨5 + (n + i), by omega, (joinPc i).symm.trans y.1, by rw [← join]; exact y.2⟩
  constructor
  · intro δ _ t e k inside clean
    obtain ⟨a, b, r, _⟩ := whole t (pre t e) k inside clean
    exact ⟨a, r, b⟩
  · rintro n d ⟨δ, _, t, k, e, done, clean, rfl, cost⟩
    obtain ⟨_, _, _, ret⟩ := whole t (pre t e) k done.1 clean
    obtain ⟨m, b⟩ := ret done.2
    refine ⟨m, b.mem, fun h => ?_, b.code, b.fit, b.aligned⟩
    rcases cost with x | x
    · exact (x.2 (b.price h)).elim
    · exact x.1

#print axioms in_pieces

end Smb.Bound.Sweep
