import Smb.Level.Rows
import Smb.Sim.Writer.Buf2
import Smb.Sum.Check

/-!
# Soundness of tables where a call is one step

`Smb.Sum.allOk` checks a list of pieces of ROM code, each against the pieces before it in the list. `calls_sound`
says what a passing check gives: from any state an entry box of a piece allows, a clean run is `Sound` until it is in
an exit box, with every cell the piece does not write unchanged (`Thru`). A routine is checked once however many
callers it has, and a caller never looks inside it.

The proof is an induction on the list, and for each piece on the number of instructions left.
-/
namespace Smb.Level
open Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

variable {δ : Type} [Device δ]

/-! ## One instruction from one box -/

private theorem nz_i (p v : UInt8) (h : p &&& 4 ≠ 0) : nz p v &&& 4 ≠ 0 := by
  simp only [nz, CPU.FN, CPU.FZ]
  revert h
  bv_decide (config := { enums := false })

set_option maxRecDepth 4000 in
/-- `minv_step_frame` for one box: only that box's check is used. -/
theorem box_step {rom : UInt16 → UInt8} {prot : UInt16 → Bool} {g : Global} {T : Table} {ram0 : UInt16 → UInt8} {b : Box}
    {t : Plan.Mach δ} (hstep : boxM rom prot g T b = true) (hc : Code rom t.p) (hb : Holds prot g ram0 b t.p)
    (hA : (∀ i, prot i = true → (CPU.step.run t).2.p.ram i = ram0 i) → AssumedOk g (CPU.step.run t).2.p.ram) :
    MInv rom prot g ram0 T (CPU.step.run t).2 ∧
      ((CPU.step.run t).2.ctrl = t.ctrl ∨ (CPU.step.run t).2.ctrl &&& 0x80 = 0) := by
  simp only [boxM, Bool.and_eq_true, Bool.or_eq_true] at hstep
  have hrel := relM_self t hb.bad
  rcases hstep with (⟨h1, h1'⟩ | h1) | ⟨h1, h1'⟩
  · have hpcb := hb.pc
    have hok := loadOk_of_box hc hb h1'
    unfold loadBox at h1
    simp only [← hpcb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at h1
    obtain ⟨⟨⟨⟨h0, h2⟩, hk⟩, _⟩, cand, hcm, hcov⟩ := h1
    have hprg : t.p.prg (t.p.regs.pc &&& 0x7FFF) = rom t.p.regs.pc := hc _ h0
    have hb1 : t.p.prg (t.p.regs.pc + 1 &&& 0x7FFF) = rom (t.p.regs.pc + 1) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    have hb2 : t.p.prg (t.p.regs.pc + 2 &&& 0x7FFF) = rom (t.p.regs.pc + 2) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    obtain ⟨v, hv⟩ := Smb.Mach.load_step hrel h0 h2 (by rw [hprg]; exact hk) (by rw [hprg, hb1, hb2]; exact hok)
      (fun v => nz_i _ v hb.i)
    rw [hprg] at hv
    generalize hkk : decode (rom t.p.regs.pc) = k at *
    have hnext : (eval k 0 0 t.p.regs 0 0 v).regs.pc = (match (generalizing := false) k with | .load _ m => t.p.regs.pc + m.size | _ => t.p.regs.pc) := by
      cases k with
      | load r m => cases r <;> cases m <;> simp [anyLoad] at hk <;> rfl
      | _ => simp [anyLoad] at hk
    refine ⟨⟨code_of_rel hv hc, inv_of_rel hv ⟨cand, ?_, ?_⟩⟩, hv.ctrl⟩
    · show cand ∈ T.at (eval k 0 0 t.p.regs 0 0 v).regs.pc
      rw [hnext]; exact hcm
    · refine load_holds (v := v) hcov hb hnext ?_ ?_ ?_ ?_ ?_ <;>
        (cases k with
         | load r m => cases r <;> cases m <;> simp [anyLoad] at hk <;> first | rfl | (intro h; first | rfl | simp [writesA, writesX, writesY] at h)
         | _ => simp [anyLoad] at hk)
  · obtain ⟨hcode, c, hcm, hcb⟩ := inv_step_box h1 hc hb
    have e := step_p t hcb.bad
    rw [e] at hA
    show (Code rom (CPU.step.run t).2.p ∧ Smb.Abs.Inv prot g ram0 T (CPU.step.run t).2.p) ∧ _
    rw [e]
    exact ⟨⟨hcode, c, hcm, hcb.holds (hA hcb.frame)⟩, Or.inl (step_ctrl t hcb.bad)⟩
  · have hok := ioOk_of_box hb h1'
    obtain ⟨h0, h2, hk, hio, hinv⟩ := io_box_next hc hb h1
    have hprg : t.p.prg (t.p.regs.pc &&& 0x7FFF) = rom t.p.regs.pc := hc _ h0
    have hb1 : t.p.prg (t.p.regs.pc + 1 &&& 0x7FFF) = rom (t.p.regs.pc + 1) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    have hb2 : t.p.prg (t.p.regs.pc + 2 &&& 0x7FFF) = rom (t.p.regs.pc + 2) :=
      hc _ (by revert h0 h2; bv_decide (config := { enums := false }))
    have hv := Smb.Mach.io_step hrel h0 h2 hk hio (by rw [hprg, hb1, hb2]; exact hok) hb.i
    exact ⟨⟨code_of_rel hv hc, inv_of_rel hv hinv⟩, hv.ctrl⟩

/-! ## Forks -/

/-- A relation between cells: they agree with one of its rows, and for the buffers' relation the two upload buffers hold
whole records. -/
def RelOk (r : Tie) (ram : Ram) : Prop :=
  (∃ row ∈ r.rows, ∀ c ∈ row, c.2.mem (ram c.1) = true) ∧ (r.buf = true → Committed.Committed 52 33 ram)

theorem bufCells_in {a : UInt16} (h : inBuf a = true) : a ∈ bufCells := by
  have k : (List.range 0x800).all (fun n => !inBuf n.toUInt16 || bufCells.contains n.toUInt16) = true := by native_decide
  have lt := UInt16.lt_iff_toNat_lt.1 (inBuf_lt h)
  have := List.all_eq_true.1 k a.toNat (List.mem_range.2 lt)
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, h] at this
  simpa using this

theorem relOk_congr {r : Tie} {f f' : Ram} (h : ∀ a ∈ r.cells, f' a = f a) (hr : RelOk r f) : RelOk r f' := by
  obtain ⟨⟨row, hm, hc⟩, hb⟩ := hr
  refine ⟨⟨row, hm, fun c hcm => ?_⟩, fun hbuf => committed_same (fun a ha => h a ?_) (hb hbuf)⟩
  · rw [h c.1]
    · exact hc c hcm
    · obtain ⟨vals, _, rfl⟩ := List.mem_map.1 hm
      exact (List.of_mem_zip hcm).1
  · unfold Tie.cells; rw [if_pos hbuf]; exact bufCells_in ha

theorem holds_pin {prot g ram0} {b : Box} {s : Plain} (h : Holds prot g ram0 b s) {c : UInt16} {v : VS}
    (hv : v.mem (s.ram c) = true) : Holds prot g ram0 (pin b c v) s := by
  refine ⟨h.pc, h.sp, h.a, h.x, h.y, h.p, h.i, h.bad, ?_, h.glob, h.frame⟩
  intro d hd
  simp only [pin, List.mem_cons, List.mem_filter] at hd
  rcases hd with rfl | hd
  · exact hv
  · exact h.cells d hd.1

theorem holds_pinRow {prot g ram0} {s : Plain} : ∀ (row : Cells) {b : Box}, Holds prot g ram0 b s →
    (∀ c ∈ row, c.2.mem (s.ram c.1) = true) → Holds prot g ram0 (pinRow b row) s
  | [], _, h, _ => h
  | c :: row, b, h, hr => by
    refine holds_pinRow row (b := if tighter b c then b else pin b c.1 c.2) ?_ fun d hd => hr d (List.mem_cons_of_mem _ hd)
    split
    · exact h
    · exact holds_pin h (hr c List.mem_cons_self)

theorem known_mem {prot g ram0} {b : Box} {s : Plain} (h : Holds prot g ram0 b s) (c : UInt16) :
    (known g b c).mem (s.ram c) = true := by
  unfold known cellVS
  cases hf : b.cells.find? (·.1 == c) with
  | none => exact h.glob c
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    have := h.cells e he
    rw [hp] at this
    exact this

theorem not_disjoint {v w : VS} {u : UInt8} (hv : v.mem u = true) (hw : w.mem u = true) : VS.disjoint v w = false := by
  cases v with
  | top => rfl
  | set l => cases w with
    | top => rfl
    | set m =>
      simp only [VS.disjoint, List.all_eq_false, Bool.not_eq_true', Bool.not_eq_false]
      exact ⟨u, by simpa [VS.mem] using hv, by simpa [VS.mem] using hw⟩

/-- The values of a cell, one box each. -/
theorem holds_split {prot g ram0} {b : Box} {s : Plain} (h : Holds prot g ram0 b s) {c : UInt16} {l : List UInt8}
    (hk : known g b c = .set l) : ∃ b' ∈ l.map (fun u => pin b c (.set [u])), Holds prot g ram0 b' s := by
  have key := known_mem h c
  rw [hk] at key
  exact ⟨_, List.mem_map.2 ⟨s.ram c, by simpa [VS.mem] using key, rfl⟩, holds_pin h (by simp [VS.mem])⟩

theorem holds_forkOne {rels : Array Tie} {keeps : List Nat} {f : Fork} {prot g ram0} {b : Box} {s : Plain}
    (hr : ∀ n ∈ keeps, RelOk rels[n]! s.ram) (h : Holds prot g ram0 b s) :
    ∃ b' ∈ forkOne rels keeps g f b, Holds prot g ram0 b' s := by
  have self : ∃ b' ∈ [b], Holds prot g ram0 b' s := ⟨b, List.mem_singleton.2 rfl, h⟩
  unfold forkOne
  split
  · split
    · split
      · rename_i hk; exact holds_split h hk
      · exact self
    · exact self
  · split
    · split
      · exact self
      · rename_i hk _; exact holds_split h hk
      · exact self
    · exact self
  · split
    · rename_i hk; exact holds_split h hk
    · exact self
  · split
    · rename_i hgo
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hgo
      split
      · rename_i v hk
        refine ⟨_, List.mem_singleton.2 rfl, holds_pin h ?_⟩
        have key := known_mem h 0x300
        rw [hk] at key
        simp only [VS.mem, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at key
        have := Reader.chain_end ((hr _ hgo.1).2 hgo.2).1.1
        rw [key, show v.toNat.toUInt16 = v.toUInt16 from UInt16.toNat_inj.1 (by simp)] at this
        simp [VS.mem, this]
      · exact self
    · exact self
  · rename_i n zero
    split
    · rename_i hgo
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hgo
      obtain ⟨⟨row, hm, hc⟩, _⟩ := hr n hgo.2
      refine ⟨pinRow b row, List.mem_map.2 ⟨row, List.mem_filter.2 ⟨hm, ?_⟩, rfl⟩, holds_pinRow row h hc⟩
      simp only [Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true]
      exact fun c hcm => not_disjoint (known_mem h c.1) (hc c hcm)
    · exact self

theorem holds_forkAll {rels : Array Tie} {keeps : List Nat} {F : List Fork} {prot g ram0} {b : Box} {s : Plain}
    (hr : ∀ n ∈ keeps, RelOk rels[n]! s.ram) (h : Holds prot g ram0 b s) :
    ∃ b' ∈ forkAll rels keeps F g b, Holds prot g ram0 b' s := by
  unfold forkAll
  have step : ∀ (L : List Fork) (l : List Box), (∃ b' ∈ l, Holds prot g ram0 b' s) →
      ∃ b' ∈ L.foldl (fun l f => l.flatMap (forkOne rels keeps g f)) l, Holds prot g ram0 b' s := by
    intro L
    induction L with
    | nil => exact fun _ h => h
    | cons f L ih =>
      rintro l ⟨b₁, hm, h₁⟩
      obtain ⟨b₂, hm₂, h₂⟩ := holds_forkOne (f := f) hr h₁
      exact ih _ ⟨b₂, List.mem_flatMap.2 ⟨b₁, hm, hm₂⟩, h₂⟩
  exact step _ _ ⟨b, List.mem_singleton.2 rfl, h⟩

/-! ## One piece -/

/-- What the pieces may assume of the RAM they start in, and of the run. `K` are cells no piece writes, and `Base`
depends only on them. -/
structure Env (S : Spec) (g : Global) (K : List UInt16) (Base : Ram → Prop) : Prop where
  keep : ∀ r r' : Ram, (∀ a ∈ K, r' a = r a) → Base r → Base r'
  lim : ∀ r, Base r → S.ok r = true → AssumedOk g r
  quiet : ∀ r, Base r → (∀ a, (gAt g a).mem (r a) = true) → S.out r = false

/-- The check of one ordinary instruction. -/
def stepM (V : List UInt16) (g : Global) (prot : UInt16 → Bool) (T : Table) (b : Box) : Bool :=
  boxM Slice.rom prot g T b && stepBoxOk V b

/-- Each of these cells is as it was, or has one of the values given. -/
def Loose (l : List (UInt16 × VS)) (r r' : Ram) : Prop := ∀ c ∈ l, r' c.1 = r c.1 ∨ c.2.mem (r' c.1) = true

theorem Loose.refl (l : List (UInt16 × VS)) (r : Ram) : Loose l r r := fun _ _ => .inl rfl

theorem Loose.trans {l : List (UInt16 × VS)} {a b c : Ram} (h : Loose l a b) (h' : Loose l b c) : Loose l a c := fun d hd => by
  rcases h' d hd with e | e
  · rw [e]; exact h d hd
  · exact .inr e

/-- The state a piece ends in, from RAM `r`: at an exit, with its relations again in force, or stopped on the way. -/
def Ends (rels : Array Tie) (g : Global) (p : Proc) (r : Ram) (c : Plan.Core) : Prop :=
  Code Slice.rom c.p ∧ c.ctrl &&& 0x80 = 0 ∧ Loose p.loose r c.p.ram ∧
    ((∃ x ∈ p.exits, Holds p.prot g r x c.p ∧ ∀ n ∈ p.keeps ++ p.owns, RelOk rels[n]! c.p.ram) ∨
      ∃ x ∈ p.aborts, Holds p.prot g r x c.p ∧ ∀ n ∈ p.keeps ++ p.owns, RelOk rels[n]! c.p.ram)

/-- A piece does what its check says. -/
def ProcSpec (S : Spec) (V : List UInt16) (rels : Array Tie) (g : Global) (Base : Ram → Prop) (p : Proc) : Prop :=
  ∀ c : Plan.Core, Code Slice.rom c.p → c.ctrl &&& 0x80 = 0 → Base c.p.ram →
    (∀ n ∈ p.keeps ++ p.owns, RelOk rels[n]! c.p.ram) →
    (∃ e ∈ p.entries, Holds p.prot g c.p.ram e c.p) → Thru S V c (Ends rels g p c.p.ram)

/-- The conclusion of `Thru` for one run. -/
def Res (S : Spec) (V : List UInt16) (Q : Plan.Core → Prop) (t : Plan.Mach δ) (k : Nat) : Prop :=
  (Sound S V t k ∧ pcAt t k ≠ 0x8178 ∧ pcAt t k ≠ Plan.idlePC) ∨
    ∃ m, m ≤ k ∧ Sound S V t m ∧ Q (Plan.Mach.run m t).core

theorem Res.after {S : Spec} {V : List UInt16} {Q : Plan.Core → Prop} {t : Plan.Mach δ} {m k : Nat} (h : Sound S V t m)
    (r : Res S V Q (Plan.Mach.run m t) k) : Res S V Q t (m + k) := by
  rcases r with ⟨s, a, b⟩ | ⟨n, hn, s, q⟩
  · exact Or.inl ⟨h.add s, by rw [pcAt_add]; exact a, by rw [pcAt_add]; exact b⟩
  · exact Or.inr ⟨m + n, by omega, h.add s, by rw [mach_run_add]; exact q⟩

/-- The state is in the table of the piece. -/
structure InT (rels : Array Tie) (g : Global) (p : Proc) (r : Ram) (t : Plan.Mach δ) (b : Box) : Prop where
  code : Code Slice.rom t.p
  off : t.ctrl &&& 0x80 = 0
  mem : b ∈ p.T.at t.p.regs.pc
  holds : Holds p.prot g r b t.p
  rel : ∀ n ∈ p.keeps, RelOk rels[n]! t.p.ram
  loose : Loose p.loose r t.p.ram

/-- The state after a call: the callee's exit, and the caller's own facts about what the callee leaves alone. -/
theorem holds_after {g : Global} {p q : Proc} {r0 r1 : Ram} {b x d : Box} {s0 s : Plain}
    (hb : Holds p.prot g r0 b s0) (hr : r1 = s0.ram) (hx : Holds q.prot g r1 x s)
    (hw : ∀ a, p.prot a = true → q.prot a = true) (h : afterCall g q b x d = true) : Holds p.prot g r0 d s := by
  subst hr
  simp only [afterCall, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hpc, hs⟩, ha⟩, hxx⟩, hy⟩, hp⟩, hc⟩ := h
  refine ⟨by rw [hx.pc, hpc], by rw [hx.sp, hs], VS.sub_sound ha hx.a, VS.sub_sound hxx hx.x, VS.sub_sound hy hx.y,
    VS.sub_sound hp hx.p, hx.i, hx.bad, fun c hcm => ?_, hx.glob, fun a ha => ?_⟩
  · rcases hc c hcm with h | ⟨hq, h⟩
    · simpa [applyW] using cellCovered_sound hx h
    · rw [hx.frame _ hq]; simpa [applyW] using cellCovered_sound hb h
  · rw [hx.frame _ (hw a ha)]; exact hb.frame a ha

theorem not_past {g : Global} {prot} {ram0 : Ram} {x : Box} {s : Plain} (h1 : Holds prot g ram0 x s) : ¬ past g x = true := by
  intro z
  unfold past at z
  have k := known_mem h1 0x300
  split at z
  · rename_i w hw
    rw [hw] at k
    simp only [VS.mem, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at k
    have := h1.glob 0x300
    rw [k] at this
    rw [this] at z; cases z
  · cases z

/-- One of the piece's own instructions at the box `b` goes to a box of its table, keeps its relations, and does nothing
to a loose cell but set it to a value given for it. -/
def OwnStep (V : List UInt16) (rels : Array Tie) (g : Global) (p : Proc) (b : Box) : Prop :=
  ∃ (pr : UInt16 → Bool) (T : Table), stepM V g pr T b = true ∧ (∀ pc, ∀ d ∈ T.at pc, d ∈ p.T.at pc) ∧
    (∀ a, p.prot a = true → pr a = true) ∧
    ∀ (r : Ram) (s : Plain) (d : Box), d ∈ T.at s.regs.pc → Holds pr g r d s →
      (∀ n ∈ p.keeps, RelOk rels[n]! r → RelOk rels[n]! s.ram) ∧ Loose p.loose r s.ram

theorem at_map {T : Table} {f : List Box → List Box} (hf : f [] = []) (pc : UInt16) : Table.at (T.map f) pc = f (T.at pc) := by
  unfold Table.at
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases T[(pc &&& 0x7FFF).toNat]? with
  | none => simp [hf]
  | some _ => rfl

theorem reset_committed {r y : Ram} (h0 : y 0x340 = 0) (h : ∀ a, a ∈ bufCells → a ≠ 0x340 → y a = r a)
    (hc : Committed.Committed 52 33 r) : Committed.Committed 52 33 y := by
  let z : Ram := fun a => if a = 0x340 then 0 else r a
  have hz : Committed.Committed 52 33 z := Reader.committed_reset2 hc (by decide) (by decide) (by simp [z])
    fun a ha _ _ => by simp [z, ha]
  refine committed_same (fun a ha => ?_) hz
  by_cases e : a = 0x340
  · subst e; simp [z, h0]
  · simp only [z, if_neg e]; exact h a (bufCells_in ha) e

theorem ownStep_of {V : List UInt16} {rels : Array Tie} {g : Global} {p : Proc} {b : Box}
    (h : (stepM V g (p.protStep rels) p.T b || resetOk (stepM V g) rels g p b) = true) : OwnStep V rels g p b := by
  rw [Bool.or_eq_true] at h
  have tied : ∀ {n a}, n ∈ p.keeps → a ∈ rels[n]!.cells → p.protStep rels a = true := fun {n a} hn ha => by
    simp only [Proc.protStep, Proc.protOwn, Bool.or_eq_true, List.contains_eq_mem, List.mem_flatMap, decide_eq_true_eq]
    exact Or.inl (Or.inr ⟨n, hn, ha⟩)
  have wide : ∀ a, p.prot a = true → p.protStep rels a = true := fun a ha => by
    simp only [Proc.protStep, Proc.protOwn, ha, Bool.true_or]
  have free : ∀ d ∈ p.loose, p.protStep rels d.1 = true := fun d hd => by
    simp only [Proc.protStep, Bool.or_eq_true, List.contains_eq_mem, List.mem_map, decide_eq_true_eq]
    exact Or.inr ⟨d, hd, rfl⟩
  rcases h with h | h
  · exact ⟨_, _, h, fun _ _ hd => hd, wide, fun r s d _ hh =>
      ⟨fun n hn hr => relOk_congr (fun a ha => hh.frame a (tied hn ha)) hr, fun d hd => .inl (hh.frame _ (free d hd))⟩⟩
  simp only [resetOk, List.any_eq_true] at h
  obtain ⟨c, _, h⟩ := h
  simp only [writeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hw, hstep⟩ := h
  refine ⟨_, _, hstep, fun pc d hd => ?_, fun a ha => ?_, fun r s d hd hh => ⟨fun n hn hr => ?_, fun l hl => ?_⟩⟩
  · rw [at_map rfl] at hd; exact (List.mem_filter.1 hd).1
  · rw [Bool.and_eq_true, bne_iff_ne]
    exact ⟨fun e => (by rw [e, hw] at ha; exact Bool.noConfusion ha), wide a ha⟩
  · rw [at_map rfl] at hd
    have hk := (List.mem_filter.1 hd).2
    simp only [fine, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq] at hk
    replace hk := hk.2
    have kc := known_mem hh c
    have same : ∀ a, a ∈ rels[n]!.cells → a ≠ c → s.ram a = r a := fun a ha e =>
      hh.frame a (by rw [Bool.and_eq_true, bne_iff_ne]; exact ⟨e, tied hn ha⟩)
    rcases hk n hn with (hno | ⟨⟨⟨hb, rfl⟩, hz⟩, htop⟩) | ⟨hb, hrow⟩
    · exact relOk_congr (fun a ha => same a ha fun e => hno (e ▸ ha)) hr
    · have z0 : s.ram 0x340 = 0 := by
        revert hz kc
        cases known g d 0x340 with
        | top => intro _ hz; exact absurd hz (by simp [isZero])
        | set l => match l with
          | [] => intro _ hz; exact absurd hz (by simp [isZero])
          | [u] => simp only [isZero, beq_iff_eq, VS.mem, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq]; intro k hz; rw [k, hz]
          | _ :: _ :: _ => intro _ hz; exact absurd hz (by simp [isZero])
      refine ⟨?_, fun _ => reset_committed z0 (fun a ha => same a (by unfold Tie.cells; rw [if_pos hb]; exact ha)) (hr.2 hb)⟩
      obtain ⟨⟨row, hm, _⟩, _⟩ := hr
      refine ⟨row, hm, fun c hcm => ?_⟩
      obtain ⟨vals, hv, rfl⟩ := List.mem_map.1 hm
      have := htop vals hv _ (List.of_mem_zip hcm).2
      revert this
      cases c.2 with
      | top => exact fun _ => rfl
      | set _ => intro z; exact absurd z (by simp [isTop])
    · refine ⟨?_, fun z => by rw [hb] at z; cases z⟩
      obtain ⟨⟨row, hm, hold⟩, _⟩ := hr
      refine ⟨row, hm, fun d hd => ?_⟩
      by_cases e : d.1 = c
      · rw [e]; exact VS.sub_sound ((hrow row hm d hd).resolve_left (not_not_intro e)) kc
      · obtain ⟨vals, _, rfl⟩ := List.mem_map.1 hm
        rw [same _ (List.of_mem_zip hd).1 e]; exact hold d hd
  · by_cases e : l.1 = c
    · rw [at_map rfl] at hd
      have hk := (List.mem_filter.1 hd).2
      simp only [fine, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hk
      have := (hk.1 l hl).resolve_left (not_not_intro e)
      rw [e]; exact .inr (VS.sub_sound this (known_mem hh c))
    · exact .inl (hh.frame _ (by rw [Bool.and_eq_true, bne_iff_ne]; exact ⟨e, free l hl⟩))

/-- What `procOk` says, as a proposition. -/
structure Checked (V : List UInt16) (rels : Array Tie) (A : List UInt16) (F : List Fork) (g : Global) (K : List UInt16)
    (heads : ByteArray) (cand : Box → List Nat) (ps : Array Proc) (i : Nat) : Prop where
  entry : ∀ e ∈ ps[i]!.entries, entryIn g ps[i]!.T e = true
  keeps : ∀ a ∈ K, ps[i]!.prot a = true
  box : ∀ pc, ∀ b ∈ ps[i]!.T.at pc,
    if A.contains b.pc then (∃ x ∈ ps[i]!.aborts, Box.le g b x = true) ∧ ∀ n ∈ ps[i]!.owns, rowIn g rels[n]! b = true
    else if ps[i]!.isExit b.pc b.s then past g b = true ∨ (∃ x ∈ ps[i]!.exits, Box.le g b x = true) ∧ ∀ n ∈ ps[i]!.owns, rowIn g rels[n]! b = true
    else if ps[i]!.isCall heads b.pc b.s then
      ∀ b' ∈ forkAll rels ps[i]!.keeps F g b, ∃ j ∈ cand b', j < i ∧ (∀ a, ps[i]!.prot a = true → ps[j]!.prot a = true) ∧
        relsOk rels g ps[i]! ps[j]! b' = true ∧ callOk g heads ps[i]! ps[j]! b' = true
    else OwnStep V rels g ps[i]! b

theorem within_sound {q p : Proc} (h : within q p = true) (a : UInt16) (ha : p.prot a = true) : q.prot a = true := by
  simp only [Proc.prot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha ⊢
  refine ⟨ha.1, ?_⟩
  simp only [within, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  exact (h a.toNat (UInt16.lt_iff_toNat_lt.1 ha.1)).resolve_right fun h' => h' ha.2

theorem checked_of_procOk {V : List UInt16} {rels : Array Tie} {A : List UInt16} {F : List Fork} {g : Global}
    {K : List UInt16} {heads : ByteArray} {cand : Box → List Nat} {ps : Array Proc} {i : Nat}
    (h : procOk (stepM V g) rels A F g heads cand K ps i = true) : Checked V rels A F g K heads cand ps i := by
  simp only [procOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun pc b hb => ?_⟩
  have := h3 _ (table_at_lt pc) b hb
  by_cases ha : A.contains b.pc = true
  · rw [if_pos ha] at this ⊢
    simpa only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] using this
  rw [if_neg ha] at this ⊢
  by_cases hx : ps[i]!.isExit b.pc b.s = true
  · rw [if_pos hx] at this ⊢
    simpa only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true] using this
  rw [if_neg hx] at this ⊢
  by_cases hc : ps[i]!.isCall heads b.pc b.s = true
  · rw [if_pos hc] at this ⊢
    simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    intro b' hb'
    obtain ⟨j, hj, ⟨⟨hlt, hok⟩, hw⟩, hr⟩ := this b' hb'
    exact ⟨j, hj, hlt, within_sound hw, hr, hok⟩
  rw [if_neg hc] at this ⊢
  exact ownStep_of this

theorem loose_in {q : Proc} {l : List (UInt16 × VS)} (h : q.gives l = true) {r r' : Ram}
    (hf : ∀ a, q.prot a = true → r' a = r a) (hl : Loose q.loose r r') : Loose l r r' := fun c hc => by
  simp only [Proc.gives, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h c hc with h | ⟨d, hd, e, hs⟩
  · exact .inl (hf _ h)
  · rw [← e]; exact (hl d hd).imp id (VS.sub_sound hs)

/-- A state the box `b` allows is allowed by any box that contains `b`. -/
theorem holds_le {prot g ram0} {b x : Box} {s : Plain} (h : Holds prot g ram0 b s) (hle : Box.le g b x = true) :
    Holds prot g ram0 x s := by
  simp only [Box.le, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨⟨hpc, hs⟩, ha⟩, hx⟩, hy⟩, hp⟩, hcells⟩ := hle
  exact ⟨by rw [h.pc, hpc], by rw [h.sp, hs], VS.sub_sound ha h.a, VS.sub_sound hx h.x, VS.sub_sound hy h.y,
    VS.sub_sound hp h.p, h.i, h.bad, fun d hd => by simpa [applyW] using cellCovered_sound h (hcells d hd), h.glob, h.frame⟩

theorem rel_of_rowIn {r : Tie} {prot g ram0} {b : Box} {s : Plain} (h : Holds prot g ram0 b s) (hr : rowIn g r b = true) :
    RelOk r s.ram := by
  simp only [rowIn, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.all_eq_true] at hr
  obtain ⟨hb, row, hm, hc⟩ := hr
  exact ⟨⟨row, hm, fun c hcm => VS.sub_sound (hc c hcm) (known_mem h c.1)⟩, fun z => by rw [z] at hb; cases hb⟩

theorem chainB_sound {g : Global} {prot} {ram0 : Ram} {x : Box} {s : Plain} (h : Holds prot g ram0 x s) {b : UInt16} :
    ∀ fuel i m, chainB g x b fuel i = some m → Committed.Chain s.ram b i m
  | 0, _, _, h' => by simp [chainB] at h'
  | fuel + 1, i, m, h' => by
    unfold chainB at h'
    have k0 := known_mem h (b + i.toUInt16)
    split at h'
    · cases h'
    · rename_i l hl
      rw [hl] at k0
      simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at k0
      split at h'
      · rename_i e
        rw [beq_iff_eq] at e
        cases h'
        rw [e, List.mem_singleton] at k0
        exact .stop k0
      · split at h'
        · cases h'
        · rename_i e
          have k2 := known_mem h (b + i.toUInt16 + 2)
          split at h'
          · rename_i c cs hc
            rw [hc] at k2
            simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq] at k2
            split at h'
            · rename_i ha
              have := List.all_eq_true.1 ha _ k2
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
              refine .cons (fun z => e ?_) this.1 ?_
              · rw [z] at k0; simpa using k0
              · rw [show Committed.recSize (s.ram (b + i.toUInt16 + 2)) = recLen c from this.2]
                exact chainB_sound h fuel _ m h'
            · cases h'
          · cases h'

theorem bufPart_sound {g : Global} {q : Proc} {prot prot'} {ram0 ram1 : Ram} {e x : Box} {s0 s : Plain} {o : UInt16}
    {len lim : Nat} {two : Bool} (h : bufPart g q e x o len lim two = true) (h0 : Holds prot g ram0 e s0)
    (h1 : Holds prot' g ram1 x s) (same : ∀ a, q.prot a = true → s.ram a = s0.ram a) :
    (∀ j, j < len → s.ram (o + j.toUInt16) = s0.ram (o + j.toUInt16)) ∨
      ∃ m, (∀ j, j < (s0.ram o).toNat → s.ram (o + 1 + j.toUInt16) = s0.ram (o + 1 + j.toUInt16)) ∧
        Committed.Chain s.ram (o + 1) (s0.ram o).toNat m ∧ m ≤ lim ∧
        ((s.ram o).toNat = m ∨ (two = true ∧ s0.ram o = 0 ∧ s.ram o = 0)) := by
  simp only [bufPart, Bool.or_eq_true, List.all_eq_true, List.mem_range] at h
  rcases h with h | h
  · exact Or.inl fun j hj => same _ (h j hj)
  have k0 := known_mem h0 o
  have k1 := known_mem h1 o
  split at h
  · rename_i v w hv hw
    rw [hv] at k0
    rw [hw] at k1
    simp only [VS.mem, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at k0 k1
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
    rcases h with h | ⟨h, h'⟩
    · have := h1.glob o
      rw [k1, h] at this; cases this
    split at h'
    · rename_i m hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h'
      refine Or.inr ⟨m, fun j hj => same _ (h j (by rw [← k0]; exact hj)), ?_, h'.1, ?_⟩
      · rw [k0]; exact chainB_sound h1 _ _ _ hm
      · rw [k0, k1]; exact h'.2.imp id fun h => ⟨h.1.1, h.1.2, h.2⟩
    · cases h'
  · cases h

theorem bufFresh_sound {g : Global} {prot} {ram1 : Ram} {x : Box} {s : Plain} {o : UInt16} {lim : Nat}
    (h : bufFresh g x o lim = true) (h1 : Holds prot g ram1 x s) :
    Committed.Chain s.ram (o + 1) 0 (s.ram o).toNat ∧ (s.ram o).toNat ≤ lim := by
  unfold bufFresh at h
  have k1 := known_mem h1 o
  split at h
  · rename_i w hw
    rw [hw] at k1
    simp only [VS.mem, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at k1
    split at h
    · rename_i m hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rw [k1, h.2]
      exact ⟨chainB_sound h1 _ _ _ hm, h.1⟩
    · cases h
  · cases h

theorem bufOk_sound {g : Global} {q : Proc} {prot prot'} {ram0 ram1 : Ram} {e x : Box} {s0 s : Plain}
    (h : bufOk g q = true) (he : e ∈ q.entries) (h0 : Holds prot g ram0 e s0) (hx : x ∈ q.exits ++ q.aborts)
    (h1 : Holds prot' g ram1 x s) (same : ∀ a, q.prot a = true → s.ram a = s0.ram a)
    (hc : Committed.Committed 52 33 s0.ram) : Committed.Committed 52 33 s.ram := by
  simp only [bufOk, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨p1, p2⟩ := (h e he x hx).resolve_left (not_past h1)
  obtain ⟨⟨c1, l1⟩, n, c2, l2, o2⟩ := hc
  constructor
  · by_cases f1 : bufFresh g x 0x300 52 = true
    · exact bufFresh_sound f1 h1
    have p1 := p1.resolve_right f1
    rcases bufPart_sound p1 h0 h1 same with u | ⟨m, keep, ch, hm, hw⟩
    · have e0 : s.ram 0x300 = s0.ram 0x300 := u 0 (by decide)
      rw [Committed.Buf1, e0]
      refine ⟨Reader.chain_congr c1 fun j _ hj => ?_, l1⟩
      have := u (1 + j) (by omega)
      rwa [Reader.toU16_add, ← UInt16.add_assoc] at this
    · rcases hw with hw | ⟨hw, _⟩
      · exact ⟨by rw [hw]; exact Reader.chain_trans c1 (fun j _ hj => keep j hj) ch, by rw [hw]; exact hm⟩
      · cases hw
  · by_cases f2 : bufFresh g x 0x340 33 = true
    · exact ⟨_, (bufFresh_sound f2 h1).1, (bufFresh_sound f2 h1).2, Or.inr rfl⟩
    have p2 := p2.resolve_right f2
    rcases bufPart_sound p2 h0 h1 same with u | ⟨m, keep, ch, hm, hw⟩
    · have e0 : s.ram 0x340 = s0.ram 0x340 := u 0 (by decide)
      refine ⟨n, Reader.chain_congr c2 fun j _ hj => ?_, l2, by rw [e0]; exact o2⟩
      have := u (1 + j) (by omega)
      rwa [Reader.toU16_add, ← UInt16.add_assoc] at this
    · refine ⟨m, ?_, hm, hw.symm.imp (fun h => by rw [h.2.2]; rfl) id⟩
      rcases o2 with z | z
      · rw [z] at ch; exact ch
      · rw [z] at ch keep; exact Reader.chain_trans c2 (fun j _ hj => keep j hj) ch

theorem mild_sound {g : Global} {r : Tie} {q : Proc} {prot prot'} {ram0 ram1 : Ram} {e x : Box} {s0 s : Plain}
    (h : mild g r q = true) (he : e ∈ q.entries) (h0 : Holds prot g ram0 e s0) (hx : x ∈ q.exits ++ q.aborts)
    (h1 : Holds prot' g ram1 x s) (same : ∀ a, q.prot a = true → s.ram a = s0.ram a) (hr : RelOk r s0.ram) :
    RelOk r s.ram := by
  simp only [mild, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hbuf, h⟩ := h
  obtain ⟨⟨row, hm, hc⟩, hb⟩ := hr
  refine ⟨⟨row, hm, fun c hcm => ?_⟩, fun z => bufOk_sound (hbuf.resolve_left (by rw [z]; decide)) he h0 hx h1 same (hb z)⟩
  have hcell : c.1 ∈ r.cells := by
    obtain ⟨vals, _, rfl⟩ := List.mem_map.1 hm
    exact (List.of_mem_zip hcm).1
  rcases h c.1 hcell with h | h
  · rw [same _ h]; exact hc c hcm
  rcases h x hx with h | h
  · have := h row hm c hcm
    simp only [bne_self_eq_false, Bool.false_eq_true, false_or] at this
    exact VS.sub_sound this (known_mem h1 c.1)
  · have k1 := known_mem h1 c.1
    have k0 := known_mem h0 c.1
    split at h
    · rename_i u hu
      rw [hu] at k1
      have := List.all_eq_true.1 h e he
      split at this
      · rename_i v hv
        rw [hv] at k0
        simp only [VS.mem, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at k0 k1
        rw [k1, beq_iff_eq.1 this, ← k0]; exact hc c hcm
      · exact absurd this (by simp)
    · exact absurd h (by simp)

theorem allOk_at {stepOk : (UInt16 → Bool) → Table → Box → Bool} {rels : Array Tie} {A : List UInt16} {F : List Fork}
    {g : Global} {K : List UInt16} {ps : Array Proc} {k : Nat} (h : allOk stepOk rels A F g K ps k = true) (i : Nat)
    (hi : i < ps.size) (hk : k ≤ i) :
    procOk stepOk rels A F g (headsOf F ps) (candAt g (candOf g ps)) K ps i = true := by
  have := parAll_sound h i hi
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  exact this.resolve_left (by omega)

/-- **A checked piece does what its check says**, if the pieces it calls do. -/
theorem proc_sound {S : Spec} {V : List UInt16} {rels : Array Tie} {A : List UInt16} {F : List Fork} {g : Global}
    {K : List UInt16} {Base : Ram → Prop} (E : Env S g K Base) {heads : ByteArray} {cand : Box → List Nat}
    {ps : Array Proc} {i : Nat} (hc : Checked V rels A F g K heads cand ps i)
    (ih : ∀ j, j < i → ProcSpec S V rels g Base ps[j]!) : ProcSpec S V rels g Base ps[i]! := by
  intro c code off base rel ⟨e, he, hold⟩ δ _ t et k hk
  subst et
  change Base t.p.ram at base
  change Holds ps[i]!.prot g t.p.ram e t.p at hold
  change ∀ n ∈ ps[i]!.keeps ++ ps[i]!.owns, RelOk rels[n]! t.p.ram at rel
  show Res S V (Ends rels g ps[i]! t.p.ram) t k
  generalize hr0 : t.p.ram = r0 at base hold ⊢
  have baseOf : ∀ {u : Plan.Mach δ} {b : Box}, InT rels g ps[i]! r0 u b → Base u.p.ram := fun {u b} h =>
    E.keep _ _ (fun a ha => h.holds.frame a (hc.keeps a ha)) base
  have zero : ∀ {u : Plan.Mach δ} {b : Box}, InT rels g ps[i]! r0 u b → Sound S V u 0 := fun {u b} h =>
    ⟨fun j hj => by rw [Nat.le_zero.1 hj]; exact h.holds.bad, fun j hj => by rw [Nat.le_zero.1 hj]; exact E.quiet _ (baseOf h) h.holds.glob,
      fun j hj => by omega, fun j hj => by omega⟩
  -- a state where the piece ends
  have ended : ∀ {k : Nat} {u : Plan.Mach δ} {b : Box}, InT rels g ps[i]! r0 u b →
      (A.contains b.pc = true ∨ ps[i]!.isExit b.pc b.s = true) → Res S V (Ends rels g ps[i]! r0) u k := by
    intro k u b h hx
    refine Or.inr ⟨0, Nat.zero_le _, zero h, h.code, h.off, h.loose, ?_⟩
    have hb := hc.box _ b h.mem
    by_cases ha : A.contains b.pc = true
    · rw [if_pos ha] at hb
      obtain ⟨⟨x, hxm, hle⟩, ho⟩ := hb
      refine Or.inr ⟨x, hxm, holds_le h.holds hle, fun n hn => ?_⟩
      rcases List.mem_append.1 hn with hn | hn
      · exact h.rel n hn
      · exact rel_of_rowIn h.holds (ho n hn)
    · rw [if_neg ha, if_pos (hx.resolve_left ha)] at hb
      obtain ⟨⟨x, hxm, hle⟩, ho⟩ := hb.resolve_left (not_past h.holds)
      refine Or.inl ⟨x, hxm, holds_le h.holds hle, fun n hn => ?_⟩
      rcases List.mem_append.1 hn with hn | hn
      · exact h.rel n hn
      · exact rel_of_rowIn h.holds (ho n hn)
  -- an ordinary or final state, when the claim holds for every shorter run
  have plain : ∀ k, (∀ k', k' < k → ∀ (u : Plan.Mach δ) (b : Box), InT rels g ps[i]! r0 u b → S.Clean u k' →
        Res S V (Ends rels g ps[i]! r0) u k') →
      ∀ (u : Plan.Mach δ) (b : Box), InT rels g ps[i]! r0 u b → ps[i]!.isCall heads b.pc b.s = false → S.Clean u k →
        Res S V (Ends rels g ps[i]! r0) u k := by
    intro k less u b h nc cl
    by_cases ha : A.contains b.pc = true
    · exact ended h (Or.inl ha)
    by_cases hx : ps[i]!.isExit b.pc b.s = true
    · exact ended h (Or.inr hx)
    have hb := hc.box _ b h.mem
    rw [if_neg ha, if_neg hx, if_neg (by rw [nc]; decide)] at hb
    obtain ⟨pr, T', hstep, sub, wide, relKeep⟩ := hb
    simp only [stepM, Bool.and_eq_true] at hstep
    obtain ⟨hstep, hok⟩ := hstep
    simp only [stepBoxOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hok
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
    have pcb : pcAt u 0 = b.pc := h.holds.pc
    cases k with
    | zero => exact Or.inl ⟨zero h, by rw [pcb]; exact h3, by rw [pcb]; exact h4⟩
    | succ k =>
      have here : Holds pr g u.p.ram b u.p := { h.holds with frame := fun _ _ => rfl }
      have next := box_step (T := T') hstep h.code here fun frame =>
        E.lim _ (E.keep _ _ (fun a ha => frame a (wide a (hc.keeps a ha))) (baseOf h))
          (by have := cl 1 (by omega); rwa [Slice.run_succ] at this)
      have e1 : Plan.Mach.run 1 u = (CPU.step.run u).2 := Slice.run_succ ..
      have off1 : (Plan.Mach.run 1 u).ctrl &&& 0x80 = 0 := by
        rw [e1]
        rcases next.2 with h' | h'
        · rw [h']; exact h.off
        · exact h'
      obtain ⟨⟨code1, b1, hm1, hh1⟩, _⟩ := next
      rw [← e1] at code1 hm1 hh1
      have h1' : InT rels g ps[i]! r0 (Plan.Mach.run 1 u) b1 := by
        exact ⟨code1, off1, sub _ _ hm1, { hh1 with frame := fun a ha => (hh1.frame a (wide a ha)).trans (h.holds.frame a ha) },
          fun n hn => (relKeep _ _ _ hm1 hh1).1 n hn (h.rel n hn), h.loose.trans (relKeep _ _ _ hm1 hh1).2⟩
      have one : Sound S V u 1 := by
        have cases1 : ∀ j, j ≤ 1 → j = 0 ∨ j = 1 := by omega
        refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
        · rcases cases1 j hj with rfl | rfl
          · exact h.holds.bad
          · exact hh1.bad
        · rcases cases1 j hj with rfl | rfl
          · exact E.quiet _ (baseOf h) h.holds.glob
          · exact E.quiet _ (baseOf h1') h1'.holds.glob
        · obtain rfl : j = 0 := by omega
          refine ⟨Slice.pc_of_box (toG0 h.holds) h1, by rw [pcb]; exact h2, Slice.not_rmw_of_box (j := 0) h.code (toG0 h.holds) h1, ?_⟩
          simp only [nmiOn, off1]; rfl
        · obtain rfl : j = 0 := by omega
          rw [pcb]; exact ⟨h3, h4, h5⟩
      rw [Nat.add_comm]
      exact Res.after one (less k (by omega) _ b1 h1' (clean_add (by rw [Nat.add_comm]; exact cl)))
  have all : ∀ k, ∀ (u : Plan.Mach δ) (b : Box), InT rels g ps[i]! r0 u b → S.Clean u k → Res S V (Ends rels g ps[i]! r0) u k := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k less =>
      intro u b h cl
      by_cases hcall : ps[i]!.isCall heads b.pc b.s = true
      · by_cases ha : A.contains b.pc = true
        · exact ended h (Or.inl ha)
        by_cases hx : ps[i]!.isExit b.pc b.s = true
        · exact ended h (Or.inr hx)
        have hb := hc.box _ b h.mem
        rw [if_neg ha, if_neg hx, if_pos hcall] at hb
        obtain ⟨b', hm', hh'⟩ := holds_forkAll (F := F) h.rel h.holds
        obtain ⟨j, _, hj, hw, hrel, hok⟩ := hb b' hm'
        simp only [callOk, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
        obtain ⟨⟨⟨e', he', hle⟩, hret⟩, habort⟩ := hok
        simp only [relsOk, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.or_eq_true,
          List.isEmpty_iff] at hrel
        obtain ⟨⟨⟨hpre, hloose⟩, hown⟩, hpost⟩ := hrel
        have he0 : Holds ps[j]!.prot g u.p.ram e' u.p :=
          { holds_le hh' hle with frame := fun _ _ => rfl }
        rcases ih j hj u.core h.code h.off (baseOf h) (fun n hn => h.rel n (hpre n hn)) ⟨e', he', he0⟩ δ u rfl k cl with
          left | ⟨m, hm, sm, hcode, hoff, hl, ⟨x, hxm, hxh, hxr⟩ | ⟨x, hxm, hxh, hxr⟩⟩
        · exact Or.inl left
        · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
          obtain ⟨d, hd, hafter, hnc⟩ := (hret x hxm).resolve_left (not_past hxh)
          have hh := holds_after hh' rfl hxh hw hafter
          refine Res.after sm (plain n (fun k' hk' => less k' (by omega)) _ d ⟨hcode, hoff, ?_, hh, fun n hn => ?_,
            h.loose.trans (loose_in hloose hxh.frame hl)⟩ hnc (clean_add cl))
          · rw [show (Plan.Mach.run m u).p.regs.pc = x.pc from hxh.pc]; exact hd
          · rcases hpost n hn with ((h' | h') | h') | h'
            · exact hxr n (List.mem_append_left _ h')
            · exact relOk_congr (fun a ha => hxh.frame a (h' a ha)) (h.rel n hn)
            · exact hxr n (List.mem_append_right _ h')
            · exact mild_sound h' he' he0 (List.mem_append_left _ hxm) hxh hxh.frame (h.rel n hn)
        · obtain ⟨d, hd, hafter⟩ := habort x hxm
          refine Or.inr ⟨m, hm, sm, hcode, hoff, h.loose.trans (loose_in hloose hxh.frame hl), Or.inr ⟨d, hd, holds_after hh' rfl hxh hw hafter, fun n hn => ?_⟩⟩
          have hown' := hown.resolve_left fun e => by rw [e] at hxm; exact absurd hxm List.not_mem_nil
          by_cases hk : n ∈ ps[i]!.keeps
          case neg =>
            have ho := hown' n ((List.mem_append.1 hn).resolve_left hk)
            exact relOk_congr (fun a ha => hxh.frame a (ho.2 a ha)) (rel_of_rowIn hh' ho.1)
          have hn := hk
          rcases hpost n hn with ((h' | h') | h') | h'
          · exact hxr n (List.mem_append_left _ h')
          · exact relOk_congr (fun a ha => hxh.frame a (h' a ha)) (h.rel n hn)
          · exact hxr n (List.mem_append_right _ h')
          · exact mild_sound h' he' he0 (List.mem_append_right _ hxm) hxh hxh.frame (h.rel n hn)
      · exact plain k less u b h (by simpa using hcall) cl
  obtain ⟨b, hm, hb⟩ := inv_of_entry (hc.entry e he) hold
  exact all k t b ⟨code, off, hm, hb, fun n hn => rel n (List.mem_append_left _ hn), hr0 ▸ Loose.refl _ _⟩ hk

/-- **The pieces of a passing check are sound**, if the first `k`, which it does not look at, are. -/
theorem calls_sound {S : Spec} {V : List UInt16} {rels : Array Tie} {A : List UInt16} {F : List Fork} {g : Global}
    {K : List UInt16} {Base : Ram → Prop} (E : Env S g K Base) {ps : Array Proc} {k : Nat}
    (h : allOk (stepM V g) rels A F g K ps k = true) (ext : ∀ i, i < k → ProcSpec S V rels g Base ps[i]!) :
    ∀ i, i < ps.size → ProcSpec S V rels g Base ps[i]! := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    rcases Nat.lt_or_ge i k with hk | hk
    · exact ext i hk
    · exact proc_sound E (checked_of_procOk (allOk_at h i hi hk)) fun j hj => ih j hj (by omega)

/-- A summary is as sound as the pieces it is of. -/
theorem ProcSpec.summary {S : Spec} {V : List UInt16} {rels : Array Tie} {F : List Fork} {g : Global} {Base : Ram → Prop}
    {ps : Array Proc} {q : Proc} (hp : ∀ i, i < ps.size → ProcSpec S V rels g Base ps[i]!)
    (h : sums rels F g ps q = true) : ProcSpec S V rels g Base q := by
  simp only [sums, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.isEmpty_iff, List.contains_eq_mem,
    decide_eq_true_eq, Bool.or_eq_true] at h
  rintro c code off base rel ⟨e, he, hold⟩
  obtain ⟨b, hb, hh⟩ := holds_forkAll (F := F) rel hold
  obtain ⟨j, _, ⟨⟨⟨⟨⟨⟨⟨hj, e', he', hle⟩, h2⟩, h3⟩, h4⟩, hl⟩, h5⟩, h6⟩⟩ := h e he b hb
  refine (hp j hj c code off base (fun n hn => rel n (h5 n hn))
    ⟨e', he', { holds_le hh hle with frame := fun _ _ => rfl }⟩).mono ?_
  rintro c' ⟨hc, ho, lo, ⟨x, hx, hh, hr⟩ | ⟨x, hx, _⟩⟩
  · obtain ⟨x', hx', hle'⟩ := h2 x hx
    have hq : Holds q.prot g c.p.ram x' c'.p :=
      { holds_le hh hle' with frame := fun a ha => hh.frame a (within_sound h4 a ha) }
    refine ⟨hc, ho, loose_in hl hh.frame lo, Or.inl ⟨x', hx', hq, fun n hn => ?_⟩⟩
    rcases h6 n hn with h | h
    · exact hr n h
    · exact relOk_congr (fun a ha => hh.frame a (h a ha)) (rel n hn)
  · rw [h3] at hx; exact absurd hx List.not_mem_nil

/-- `ProcSpec.summary` with a relation between the RAM before and after, which holds between the entry and each exit of
the pieces that start where `q` does. -/
theorem ProcSpec.effect {S : Spec} {V : List UInt16} {rels : Array Tie} {F : List Fork} {g : Global} {Base : Ram → Prop}
    {ps : Array Proc} {q : Proc} (hp : ∀ i, i < ps.size → ProcSpec S V rels g Base ps[i]!)
    (h : sums rels F g ps q = true) {R : Ram → Ram → Prop} {f : Box → Box → Bool}
    (hf : ∀ i, i < ps.size → ∀ e ∈ ps[i]!.entries, (∃ b ∈ q.entries, e.pc = b.pc) → ∀ x ∈ ps[i]!.exits, f e x = true)
    (hR : ∀ {e x : Box} {r r' : Ram}, f e x = true → (∀ a, (known g e a).mem (r a) = true) →
      (∀ a, (known g x a).mem (r' a) = true) → R r r')
    {c : Plan.Core} (code : Code Slice.rom c.p) (off : c.ctrl &&& 0x80 = 0) (base : Base c.p.ram)
    (rel : ∀ n ∈ q.keeps ++ q.owns, RelOk rels[n]! c.p.ram) (hold : ∃ e ∈ q.entries, Holds q.prot g c.p.ram e c.p) :
    Thru S V c fun c' => Ends rels g q c.p.ram c' ∧ R c.p.ram c'.p.ram := by
  simp only [sums, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.isEmpty_iff, List.contains_eq_mem,
    decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨e, he, hold⟩ := hold
  obtain ⟨b, hb, hh⟩ := holds_forkAll (F := F) rel hold
  obtain ⟨j, _, ⟨⟨⟨⟨⟨⟨⟨hj, e', he', hle⟩, h2⟩, h3⟩, h4⟩, hl⟩, h5⟩, h6⟩⟩ := h e he b hb
  have hee : Holds ps[j]!.prot g c.p.ram e' c.p := { holds_le hh hle with frame := fun _ _ => rfl }
  refine (hp j hj c code off base (fun n hn => rel n (h5 n hn)) ⟨e', he', hee⟩).mono ?_
  rintro c' ⟨hc, ho, lo, ⟨x, hx, hh', hr⟩ | ⟨x, hx, _⟩⟩
  · refine ⟨⟨hc, ho, loose_in hl hh'.frame lo, Or.inl ?_⟩, hR (hf j hj e' he' ⟨e, he, hee.pc.symm.trans hold.pc⟩ x hx) (known_mem hee) (known_mem hh')⟩
    obtain ⟨x', hx', hle'⟩ := h2 x hx
    have hq : Holds q.prot g c.p.ram x' c'.p :=
      { holds_le hh' hle' with frame := fun a ha => hh'.frame a (within_sound h4 a ha) }
    refine ⟨x', hx', hq, fun n hn => ?_⟩
    rcases h6 n hn with h | h
    · exact hr n h
    · exact relOk_congr (fun a ha => hh'.frame a (h a ha)) (rel n hn)
  · rw [h3] at hx; exact absurd hx List.not_mem_nil

#print axioms calls_sound

end Smb.Level
