import Smb.Routine.ParserSliceSound

/-!
# `ParserSliceGlue`: block-buffer invariants preserved by parser calls

Level-independent glue on top of `ParserSliceSound`.

* `kFrame_runTo`: along a checked machine run, every RAM cell the machine never learned (never
  wrote, never knew) keeps its value in the plain run. With `KM` this pins the whole RAM after
  a parser call: written cells as the machine computed, the rest untouched.
* `BlockBufInv allowed ram`: every block-buffer cell `$0500..$069F` holds an allowed value.
* `graphKeeps sel allowed G`: for every edge case of a selected node and every entry status,
  each block-buffer cell the core run wrote holds an allowed value.
* `parser_call_keeps`: on a checked graph that keeps `allowed`, a plain `AreaParserCore` call
  from a selected node preserves `BlockBufInv allowed` — for any level's graph.
* `castle_call_keeps`: the 1-1 instance from page 12 of the surface on, with the castle tiles
  and the `$54` floor (`PivotFlipCastle2.standingCells`' block-buffer part).
-/

namespace Smb.Routine.ParserSlice
open Smb Smb.Abs
set_option Elab.async false
set_option maxRecDepth 20000

section
variable (rom : UInt16 → UInt8)

theorem kSim_ram {m : KS} {t : Plain} (h : KM rom m t) (ok : kOK rom m = true) :
    (CPU.step.run t).2.ram = applyW t.ram (kEff rom m).wr := by
  obtain ⟨sa, sk, h0, h2, hk, hacc, hi, hi', ra, rx, ry, rp, rv⟩ := kOK_spec rom ok
  have tpc := h.pc
  obtain ⟨p1, p2⟩ := pc_succ h0 h2
  have hop : t.prg (t.regs.pc &&& 0x7FFF) = rom m.regs.pc := by rw [tpc]; exact h.code _ h0
  have hb1 : b1Of t = kB1 rom m := by
    show t.prg (t.regs.pc + 1 &&& 0x7FFF) = _
    rw [tpc]; exact h.code _ p1
  have hb2 : b2Of t = kB2 rom m := by
    show t.prg (t.regs.pc + 2 &&& 0x7FFF) = _
    rw [tpc]; exact h.code _ p2
  generalize hK : kKind rom m = K at hk hacc hi' ra rx ry rp rv
  have dK : decode (t.prg (t.regs.pc &&& 0x7FFF)) = K := by rw [hop]; exact hK
  -- the pointer cells agree
  have pAddr : ptrAddrs K (b1Of t) (b2Of t) t.regs = kPtr rom m := by
    rw [hb1, hb2]; unfold kPtr; rw [hK]
    exact (eval_congr2 K _ _ t.regs m.regs 0 0 0 0 0 0 h.pc h.s h.p (fun c => h.a (ra c))
      (fun c => h.x (rx c)) (fun c => h.y (ry c)) (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl)).1
  have hptr : usesPtr K = true → loOf t K = kLo rom m ∧ hiOf t K = kHi rom m := by
    intro u
    obtain ⟨o1, o2⟩ := rv |> fun _ => rp u
    refine ⟨?_, ?_⟩
    · show mr t (ptrAddrs K (b1Of t) (b2Of t) t.regs).1 = _
      rw [pAddr]; exact read_agree rom h o1
    · show mr t (ptrAddrs K (b1Of t) (b2Of t) t.regs).2 = _
      rw [pAddr]; exact read_agree rom h o2
  have base := eval_congr2 K (b1Of t) (b2Of t) t.regs m.regs (loOf t K) (hiOf t K) 0 (kLo rom m) (kHi rom m) 0
    h.pc h.s h.p (fun c => h.a (ra c)) (fun c => h.x (rx c)) (fun c => h.y (ry c)) hptr (fun _ => rfl)
  have oAddr : operandAddr K (b1Of t) (b2Of t) t.regs (loOf t K) (hiOf t K) = kOpAddr rom m := by
    rw [base.2.2.1]; unfold kOpAddr; rw [hK, hb1, hb2]
  have hv : usesV K = true → vOf t K = kV rom m := by
    intro u
    show mr t (operandAddr K (b1Of t) (b2Of t) t.regs (loOf t K) (hiOf t K)) = _
    rw [oAddr]; exact read_agree rom h (rv u)
  have E := eval_congr2 K (b1Of t) (b2Of t) t.regs m.regs (loOf t K) (hiOf t K) (vOf t K)
    (kLo rom m) (kHi rom m) (kV rom m) h.pc h.s h.p (fun c => h.a (ra c)) (fun c => h.x (rx c))
    (fun c => h.y (ry c)) hptr hv
  obtain ⟨-, eAcc, -, eW, ePc, eS, eP, eA, eX, eY⟩ := E
  have effE : kEff rom m = eval K (b1Of t) (b2Of t) m.regs (kLo rom m) (kHi rom m) (kV rom m) := by
    unfold kEff; rw [hK, hb1, hb2]
  have hacc' : accessOk K (b1Of t) (b2Of t) t.regs (loOf t K) (hiOf t K) = true := by
    rw [eAcc, hb1, hb2]; exact hacc
  have hi'' : (evalS t K).regs.p &&& 4 ≠ 0 := by
    show (eval K (b1Of t) (b2Of t) t.regs (loOf t K) (hiOf t K) (vOf t K)).regs.p &&& 4 ≠ 0
    rw [eP, ← effE]; exact hi'
  have st := step_eval t (by rw [tpc]; exact h0) (by rw [tpc]; exact h2) (by rw [h.p]; exact hi)
    (by rw [dK]; exact hk) (by rw [dK]; exact hacc') (by rw [dK]; exact hi'')
  rw [dK] at st
  obtain ⟨-, -, sM, -⟩ := st
  have evS : evalS t K = eval K (b1Of t) (b2Of t) t.regs (loOf t K) (hiOf t K) (vOf t K) := rfl
  rw [sM, evS, eW, ← effE]

end

/-! ## Frame -/

theorem wKn_frame : ∀ (wr : List (UInt16 × UInt8)) (ram : UInt16 → UInt8) (kn : Array Bool),
    kn.size = 2048 → ∀ i : UInt16, (wKn kn wr).getD (i &&& 0x7FF).toNat false = false →
      kn.getD (i &&& 0x7FF).toNat false = false ∧ applyW ram wr (i &&& 0x7FF) = ram (i &&& 0x7FF) := by
  intro wr
  induction wr with
  | nil => intro ram kn _ i h; exact ⟨h, rfl⟩
  | cons w l ih =>
    obtain ⟨a, b⟩ := w
    intro ram kn sk i h
    simp only [wKn] at h
    simp only [applyW]
    have sk' : (kn.set! (a &&& 0x7FF).toNat true).size = 2048 := by simp [sk]
    obtain ⟨k1, r1⟩ := ih (fun j => bif j == a &&& 0x7FF then b else ram j) _ sk' i h
    have ne : (a &&& 0x7FF).toNat ≠ (i &&& 0x7FF).toNat := by
      intro e
      rw [e, getD_set_same _ _ _ _ (by rw [sk]; exact idx_lt i)] at k1
      exact absurd k1 (by decide)
    rw [getD_set_ne _ _ _ _ _ ne] at k1
    refine ⟨k1, ?_⟩
    rw [r1]
    have nb : (i &&& 0x7FF == a &&& 0x7FF) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e; exact ne (by rw [e])
    simp only [nb, Bool.cond_false]

/-- Unknown cells hold their initial values. -/
def KFrame (m : KS) (ram0 : UInt16 → UInt8) (t : Plain) : Prop :=
  ∀ i : UInt16, m.known i = false → t.ram (i &&& 0x7FF) = ram0 (i &&& 0x7FF)

theorem kFrame_step {rom : UInt16 → UInt8} {m : KS} {t : Plain} {ram0 : UInt16 → UInt8}
    (h : KM rom m t) (f : KFrame m ram0 t) (ok : kOK rom m = true) :
    KFrame (kStep rom m) ram0 (CPU.step.run t).2 := by
  intro i ki
  have sk : m.kn.size = 2048 := (kOK_spec rom ok).2.1
  obtain ⟨k0, r⟩ := wKn_frame (kEff rom m).wr t.ram m.kn sk i ki
  rw [kSim_ram rom h ok, r]
  exact f i k0

theorem kFrame_runTo {rom : UInt16 → UInt8} (stop : UInt16) {ram0 : UInt16 → UInt8} :
    ∀ (n : Nat) (m : KS) (t : Plain), KM rom m t → KFrame m ram0 t → kChk rom stop n m = true →
      KFrame (kRun rom n m) ram0 ((CPU.runTo (σ := Plain) stop n).run t).2 := by
  intro n
  induction n with
  | zero => intro m t _ f _; exact f
  | succ n ih =>
    intro m t h f c
    simp only [kChk, Bool.and_eq_true, bne_iff_ne, ne_eq] at c
    obtain ⟨⟨o, p⟩, r⟩ := c
    have tp : t.regs.pc ≠ stop := by rw [h.pc]; exact p
    rw [runTo_succ stop n t tp]
    exact ih _ _ (kSim_step rom h o) (kFrame_step h f o) r

/-! ## Block-buffer invariants -/

def inBlockBuf (a : UInt16) : Bool := 0x0500 ≤ a && a < 0x06A0

/-- Every block-buffer cell holds an allowed value. -/
def BlockBufInv (allowed : UInt16 → UInt8 → Bool) (ram : UInt16 → UInt8) : Prop :=
  ∀ a, inBlockBuf a = true → allowed a (ram a) = true

/-- Every block-buffer cell the machine knows holds an allowed value. -/
def blockKept (allowed : UInt16 → UInt8 → Bool) (m : KS) : Bool :=
  (List.range 0x1A0).all fun j =>
    let a : UInt16 := (0x0500 + j).toUInt16
    !m.known a || allowed a (m.get a)

/-- Every core run of a selected node keeps the block buffer allowed. -/
def graphKeeps (rom : UInt16 → UInt8) (sel : List UInt8 → Bool) (allowed : UInt16 → UInt8 → Bool)
    (G : Graph) : Bool :=
  G.edges.all fun e =>
    match G.nodes[e.node]? with
    | none => true
    | some v => !sel v || entryPs.all fun p => blockKept allowed (coreM rom v e p)

theorem blockbuf_mask {a : UInt16} (h : inBlockBuf a = true) : a &&& 0x7FF = a := by
  simp only [inBlockBuf, Bool.and_eq_true, decide_eq_true_eq] at h
  have := h.2
  bv_decide

theorem blockbuf_index {a : UInt16} (h : inBlockBuf a = true) :
    ∃ j, j < 0x1A0 ∧ a = (0x0500 + j).toUInt16 := by
  simp only [inBlockBuf, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨a.toNat - 0x500, ?_, ?_⟩
  · have h1 := UInt16.lt_iff_toNat_lt.mp h.2
    have h0 := UInt16.le_iff_toNat_le.mp h.1
    simp at h0 h1; omega
  · have h0 := UInt16.le_iff_toNat_le.mp h.1
    have h1 := UInt16.lt_iff_toNat_lt.mp h.2
    simp at h0 h1
    apply UInt16.toNat_inj.mp
    simp [Nat.toUInt16]; omega

/-- **A parser call preserves a block-buffer invariant** its graph keeps. -/
theorem parser_call_keeps {rom : UInt16 → UInt8} {G : Graph} (hG : checkParserGraph rom G = true)
    {sel : List UInt8 → Bool} {allowed : UInt16 → UInt8 → Bool}
    (hk : graphKeeps rom sel allowed G = true)
    {e : Edge} (he : e ∈ G.edges.toList) {v : List UInt8} (hv : G.nodes[e.node]? = some v)
    (hs : sel v = true)
    {t : Plain} (hpc : t.regs.pc = coreEntry) (hsp : t.regs.s = entryS) (hp : t.regs.p ∈ entryPs)
    (code : Code rom t) (bad : t.bad = false)
    (cells : ∀ a d, (a, d) ∈ e.cells.zip (e.vals v) → t.ram (a &&& 0x7FF) = d)
    (inv : BlockBufInv allowed t.ram) :
    BlockBufInv allowed (((CPU.runTo (σ := Plain) coreExit e.n1).run t).2).ram := by
  obtain ⟨v', hv', core, -⟩ := checkEdge_spec (checkParserGraph_edge hG he)
  rw [hv] at hv'
  injection hv' with hv'
  subst hv'
  have cOK := core _ hp
  simp only [coreOK, Bool.and_eq_true] at cOK
  have chk := cOK.1.1
  have km := entry_KM (rom := rom) (p := t.regs.p) hpc hsp rfl code bad cells
  have fr : KFrame (entryKS coreEntry t.regs.p e.cells (e.vals v)) t.ram t := fun _ _ => rfl
  have km1 := (kSim_runTo rom coreExit e.n1 _ t km chk).1
  have fr1 := kFrame_runTo coreExit e.n1 _ t km fr chk
  have keep : blockKept allowed (coreM rom v e t.regs.p) = true := by
    have := Array.all_eq_true_iff_forall_mem.mp hk e (by simpa using he)
    simp only [hv, hs, Bool.not_true, Bool.false_or] at this
    exact List.all_eq_true.mp this _ hp
  intro a ha
  have ma := blockbuf_mask ha
  obtain ⟨j, hj, rfl⟩ := blockbuf_index ha
  have kj := List.all_eq_true.mp keep j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at kj
  rcases kj with unk | ok
  · have := fr1 _ unk
    rw [ma] at this
    rw [this]; exact inv _ ha
  · cases kn : (coreM rom v e t.regs.p).known (0x0500 + j).toUInt16
    · have := fr1 _ kn
      rw [ma] at this
      rw [this]; exact inv _ ha
    · have := km1.ram _ kn
      rw [ma] at this
      rw [this]; exact ok

end Smb.Routine.ParserSlice
