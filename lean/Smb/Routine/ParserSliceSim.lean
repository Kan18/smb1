import Smb.Routine.RunThrough

/-!
# `SliceSim`: a known-cell machine for deterministic ROM routines

A generalisation of `WP2LiveCloseClearLen`'s concrete machine. The machine `KS` carries the
registers, a full copy of RAM (`ram`, 2048 bytes) and a mask `kn` of the RAM cells whose value is
*known*, plus one known flag for each of `A`, `X`, `Y` (the program counter, stack pointer and
status register are always exact).

One machine step is `Abs.eval` on the decoded ROM opcode with the operand bytes read from the
machine (`kStep`). The step is checked by `kOK`: the plain-step side conditions of
`AbsSem.step_eval`, and every RAM cell or register the instruction reads is known. A write
makes its cell known; a register write makes the register known.

`kSim_step`: when a plain state agrees with the machine on its known cells and registers, the
checked machine step and the plain step agree again. `kSim_runTo` lifts this to runs, so a
routine's output on its known cells is computed once by `native_decide` on the machine and
transferred to every plain state that agrees with the input slice — whatever the other 2 KB
of RAM hold.
-/

namespace Smb.Routine.ParserSlice
open Smb Smb.Abs
set_option Elab.async false
set_option maxRecDepth 20000

/-- The machine: exact `pc`/`s`/`p`, known flags for `A`/`X`/`Y`, RAM and its known mask. -/
structure KS where
  regs : Regs
  ka : Bool
  kx : Bool
  ky : Bool
  ram : Array UInt8
  kn : Array Bool

/-- RAM cell `i` (mirrored to 2 KB). -/
def KS.get (m : KS) (i : UInt16) : UInt8 := m.ram.getD (i &&& 0x7FF).toNat 0
/-- Whether RAM cell `i` is known. -/
def KS.known (m : KS) (i : UInt16) : Bool := m.kn.getD (i &&& 0x7FF).toNat false

variable (rom : UInt16 → UInt8)

/-- A read on the machine: RAM below `$2000`, otherwise ROM. -/
def kRead (m : KS) (a : UInt16) : UInt8 := bif a < 0x2000 then m.get a else rom a

/-- A read the machine can answer exactly. -/
def kReadOk (m : KS) (a : UInt16) : Bool := (a < 0x2000 && m.known a) || 0x8000 ≤ a

def kKind (m : KS) : Kind := decode (rom m.regs.pc)
def kB1 (m : KS) : UInt8 := rom (m.regs.pc + 1)
def kB2 (m : KS) : UInt8 := rom (m.regs.pc + 2)
def kPtr (m : KS) : UInt16 × UInt16 := ptrAddrs (kKind rom m) (kB1 rom m) (kB2 rom m) m.regs
def kLo (m : KS) : UInt8 := kRead rom m (kPtr rom m).1
def kHi (m : KS) : UInt8 := kRead rom m (kPtr rom m).2
def kOpAddr (m : KS) : UInt16 := operandAddr (kKind rom m) (kB1 rom m) (kB2 rom m) m.regs (kLo rom m) (kHi rom m)
def kV (m : KS) : UInt8 := kRead rom m (kOpAddr rom m)

def kEff (m : KS) : Eff :=
  eval (kKind rom m) (kB1 rom m) (kB2 rom m) m.regs (kLo rom m) (kHi rom m) (kV rom m)

/-- Writes, in order, to the RAM copy. -/
def wArr : Array UInt8 → List (UInt16 × UInt8) → Array UInt8
  | r, [] => r
  | r, (a, b) :: l => wArr (r.set! (a &&& 0x7FF).toNat b) l

/-- Written cells become known. -/
def wKn : Array Bool → List (UInt16 × UInt8) → Array Bool
  | r, [] => r
  | r, (a, _) :: l => wKn (r.set! (a &&& 0x7FF).toNat true) l

def kStep (m : KS) : KS :=
  let k := kKind rom m
  let e := kEff rom m
  ⟨e.regs, m.ka || writesA k, m.kx || writesX k, m.ky || writesY k, wArr m.ram e.wr, wKn m.kn e.wr⟩

/-- The checked step: `step_eval`'s side conditions, and every read known. -/
def kOK (m : KS) : Bool :=
  let pc := m.regs.pc
  let k := kKind rom m
  m.ram.size == 2048 && m.kn.size == 2048 &&
    decide (0x8000 ≤ pc) && decide (pc ≤ 0xFFF0) && k != .unknown &&
    accessOk k (kB1 rom m) (kB2 rom m) m.regs (kLo rom m) (kHi rom m) &&
    (m.regs.p &&& 4 != 0) && ((kEff rom m).regs.p &&& 4 != 0) &&
    (!readsA k || m.ka) && (!readsX k || m.kx) && (!readsY k || m.ky) &&
    (!usesPtr k || (kReadOk m (kPtr rom m).1 && kReadOk m (kPtr rom m).2)) &&
    (!usesV k || kReadOk m (kOpAddr rom m))

/-! ## Agreement -/

/-- A plain state the machine describes. -/
structure KM (m : KS) (t : Plain) : Prop where
  pc : t.regs.pc = m.regs.pc
  s : t.regs.s = m.regs.s
  p : t.regs.p = m.regs.p
  a : m.ka = true → t.regs.a = m.regs.a
  x : m.kx = true → t.regs.x = m.regs.x
  y : m.ky = true → t.regs.y = m.regs.y
  ram : ∀ i : UInt16, m.known i = true → t.ram (i &&& 0x7FF) = m.get i
  code : Code rom t
  bad : t.bad = false

theorem read_agree {m : KS} {t : Plain} (h : KM rom m t) {a : UInt16} (ok : kReadOk m a = true) :
    mr t a = kRead rom m a := by
  simp only [kReadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  show Plain.memRead t.ram t.prg a = _
  unfold Plain.memRead kRead Plain.inRam
  rcases ok with ⟨lo, kn⟩ | hi
  · simp only [lo, decide_true, Bool.cond_true]
    exact h.ram a kn
  · have nlo : ¬ a < 0x2000 := by
      intro c; have : (0x8000 : UInt16) ≤ 0x2000 := UInt16.le_trans hi (UInt16.le_of_lt c)
      exact absurd this (by decide)
    simp only [nlo, decide_false, Bool.cond_false]
    exact h.code a hi

/-- `eval` on two register files and reads that agree on everything the instruction uses. -/
theorem eval_congr2 (k : Kind) (b1 b2 : UInt8) (r r' : Regs) (lo hi v lo' hi' v' : UInt8)
    (hpc : r.pc = r'.pc) (hs : r.s = r'.s) (hp : r.p = r'.p)
    (ha : readsA k = true → r.a = r'.a) (hx : readsX k = true → r.x = r'.x)
    (hy : readsY k = true → r.y = r'.y)
    (hptr : usesPtr k = true → lo = lo' ∧ hi = hi') (hv : usesV k = true → v = v') :
    ptrAddrs k b1 b2 r = ptrAddrs k b1 b2 r' ∧
    accessOk k b1 b2 r lo hi = accessOk k b1 b2 r' lo' hi' ∧
    operandAddr k b1 b2 r lo hi = operandAddr k b1 b2 r' lo' hi' ∧
    (eval k b1 b2 r lo hi v).wr = (eval k b1 b2 r' lo' hi' v').wr ∧
    (eval k b1 b2 r lo hi v).regs.pc = (eval k b1 b2 r' lo' hi' v').regs.pc ∧
    (eval k b1 b2 r lo hi v).regs.s = (eval k b1 b2 r' lo' hi' v').regs.s ∧
    (eval k b1 b2 r lo hi v).regs.p = (eval k b1 b2 r' lo' hi' v').regs.p ∧
    (if readsA k || writesA k then (eval k b1 b2 r lo hi v).regs.a = (eval k b1 b2 r' lo' hi' v').regs.a
      else (eval k b1 b2 r lo hi v).regs.a = r.a ∧ (eval k b1 b2 r' lo' hi' v').regs.a = r'.a) ∧
    (if readsX k || writesX k then (eval k b1 b2 r lo hi v).regs.x = (eval k b1 b2 r' lo' hi' v').regs.x
      else (eval k b1 b2 r lo hi v).regs.x = r.x ∧ (eval k b1 b2 r' lo' hi' v').regs.x = r'.x) ∧
    (if readsY k || writesY k then (eval k b1 b2 r lo hi v).regs.y = (eval k b1 b2 r' lo' hi' v').regs.y
      else (eval k b1 b2 r lo hi v).regs.y = r.y ∧ (eval k b1 b2 r' lo' hi' v').regs.y = r'.y) := by
  obtain ⟨pc, a, x, y, s, p⟩ := r
  obtain ⟨pc', a', x', y', s', p'⟩ := r'
  simp only at hpc hs hp ha hx hy
  subst hpc hs hp
  have e1 := eval_agree k b1 b2 pc a x y s p lo hi v
  have e2 := eval_agree k b1 b2 pc a' x' y' s p lo' hi' v'
  have hA : (if readsA k then a else 0) = (if readsA k then a' else 0) := by
    cases c : readsA k
    · rfl
    · simp [ha c]
  have hX : (if readsX k then x else 0) = (if readsX k then x' else 0) := by
    cases c : readsX k
    · rfl
    · simp [hx c]
  have hY : (if readsY k then y else 0) = (if readsY k then y' else 0) := by
    cases c : readsY k
    · rfl
    · simp [hy c]
  have hl : (if usesPtr k then lo else 0) = (if usesPtr k then lo' else 0) := by
    cases c : usesPtr k
    · rfl
    · simp [(hptr c).1]
  have hh : (if usesPtr k then hi else 0) = (if usesPtr k then hi' else 0) := by
    cases c : usesPtr k
    · rfl
    · simp [(hptr c).2]
  have hvv : (if usesV k then v else 0) = (if usesV k then v' else 0) := by
    cases c : usesV k
    · rfl
    · simp [hv c]
  simp only [hA, hX, hY, hl, hh, hvv] at e1
  obtain ⟨p1, a1, o1, w1, pc1, s1, pp1, ra1, rx1, ry1⟩ := e1
  obtain ⟨p2, a2, o2, w2, pc2, s2, pp2, ra2, rx2, ry2⟩ := e2
  refine ⟨p1.symm.trans p2, a1.symm.trans a2, o1.symm.trans o2, w1.symm.trans w2,
    pc1.symm.trans pc2, s1.symm.trans s2, pp1.symm.trans pp2, ?_, ?_, ?_⟩
  · by_cases c : (readsA k || writesA k) = true
    · simp only [c, ↓reduceIte] at ra1 ra2 ⊢; exact ra1.symm.trans ra2
    · simp only [c, Bool.false_eq_true, ↓reduceIte] at ra1 ra2 ⊢; exact ⟨ra1, ra2⟩
  · by_cases c : (readsX k || writesX k) = true
    · simp only [c, ↓reduceIte] at rx1 rx2 ⊢; exact rx1.symm.trans rx2
    · simp only [c, Bool.false_eq_true, ↓reduceIte] at rx1 rx2 ⊢; exact ⟨rx1, rx2⟩
  · by_cases c : (readsY k || writesY k) = true
    · simp only [c, ↓reduceIte] at ry1 ry2 ⊢; exact ry1.symm.trans ry2
    · simp only [c, Bool.false_eq_true, ↓reduceIte] at ry1 ry2 ⊢; exact ⟨ry1, ry2⟩

/-! ## Writes -/

theorem idx_lt (a : UInt16) : (a &&& 0x7FF).toNat < 2048 := by
  rw [UInt16.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem getD_set_same {α} (arr : Array α) (i : Nat) (v d : α) (h : i < arr.size) :
    (arr.set! i v).getD i d = v := by
  simp [Array.getD_eq_getD_getElem?, Array.set!, h]

theorem getD_set_ne {α} (arr : Array α) (i j : Nat) (v d : α) (h : i ≠ j) :
    (arr.set! i v).getD j d = arr.getD j d := by
  simp [Array.getD_eq_getD_getElem?, Array.set!, h]

theorem mask_idem (a : UInt16) : (a &&& 0x7FF) &&& 0x7FF = a &&& 0x7FF := by
  rw [UInt16.and_assoc]; rfl

theorem idx_eq {a b : UInt16} (h : (a &&& 0x7FF).toNat = (b &&& 0x7FF).toNat) : a &&& 0x7FF = b &&& 0x7FF :=
  UInt16.toNat_inj.mp h

theorem wArr_size : ∀ (l : List (UInt16 × UInt8)) (r : Array UInt8), (wArr r l).size = r.size
  | [], _ => rfl
  | (a, b) :: l, r => by simp only [wArr]; rw [wArr_size l]; simp

theorem wKn_size : ∀ (l : List (UInt16 × UInt8)) (r : Array Bool), (wKn r l).size = r.size
  | [], _ => rfl
  | (a, b) :: l, r => by simp only [wKn]; rw [wKn_size l]; simp

/-- Applying the same writes keeps the plain RAM equal to the copy on the known cells. -/
theorem writes_agree : ∀ (l : List (UInt16 × UInt8)) (ram : UInt16 → UInt8) (arr : Array UInt8)
    (kn : Array Bool), arr.size = 2048 → kn.size = 2048 →
    (∀ i : UInt16, kn.getD (i &&& 0x7FF).toNat false = true →
      ram (i &&& 0x7FF) = arr.getD (i &&& 0x7FF).toNat 0) →
    ∀ i : UInt16, (wKn kn l).getD (i &&& 0x7FF).toNat false = true →
      applyW ram l (i &&& 0x7FF) = (wArr arr l).getD (i &&& 0x7FF).toNat 0 := by
  intro l
  induction l with
  | nil => intro ram arr kn _ _ h i hk; exact h i hk
  | cons w l ih =>
    obtain ⟨a, b⟩ := w
    intro ram arr kn sa sk h i hk
    simp only [applyW, wArr, wKn] at hk ⊢
    apply ih _ _ _ (by simp [sa]) (by simp [sk]) _ i hk
    intro j hj
    have la := idx_lt a
    by_cases e : j &&& 0x7FF = a &&& 0x7FF
    · simp only [e, BEq.rfl, Bool.cond_true]
      rw [getD_set_same _ _ _ _ (by rw [sa]; exact la)]
    · have ne : (j &&& 0x7FF).toNat ≠ (a &&& 0x7FF).toNat := fun c => e (idx_eq c)
      have nb : (j &&& 0x7FF == a &&& 0x7FF) = false := by simpa using e
      simp only [nb, Bool.cond_false]
      rw [getD_set_ne _ _ _ _ _ (Ne.symm ne)] at hj
      rw [getD_set_ne _ _ _ _ _ (Ne.symm ne)]
      exact h j hj

/-! ## The step -/

theorem kOK_spec {m : KS} (ok : kOK rom m = true) :
    m.ram.size = 2048 ∧ m.kn.size = 2048 ∧
    0x8000 ≤ m.regs.pc ∧ m.regs.pc ≤ 0xFFF0 ∧ kKind rom m ≠ .unknown ∧
    accessOk (kKind rom m) (kB1 rom m) (kB2 rom m) m.regs (kLo rom m) (kHi rom m) = true ∧
    m.regs.p &&& 4 ≠ 0 ∧ (kEff rom m).regs.p &&& 4 ≠ 0 ∧
    (readsA (kKind rom m) = true → m.ka = true) ∧ (readsX (kKind rom m) = true → m.kx = true) ∧
    (readsY (kKind rom m) = true → m.ky = true) ∧
    (usesPtr (kKind rom m) = true → kReadOk m (kPtr rom m).1 = true ∧ kReadOk m (kPtr rom m).2 = true) ∧
    (usesV (kKind rom m) = true → kReadOk m (kOpAddr rom m) = true) := by
  simp only [kOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sa, sk⟩, h0⟩, h2⟩, hk⟩, hacc⟩, hi⟩, hi'⟩, ra⟩, rx⟩, ry⟩, rp⟩, rv⟩ := ok
  refine ⟨sa, sk, h0, h2, hk, hacc, hi, hi', ?_, ?_, ?_, ?_, ?_⟩
  · intro c; rcases ra with r | r
    · rw [c] at r; exact absurd r (by decide)
    · exact r
  · intro c; rcases rx with r | r
    · rw [c] at r; exact absurd r (by decide)
    · exact r
  · intro c; rcases ry with r | r
    · rw [c] at r; exact absurd r (by decide)
    · exact r
  · intro c; rcases rp with r | r
    · rw [c] at r; exact absurd r (by decide)
    · exact r
  · intro c; rcases rv with r | r
    · rw [c] at r; exact absurd r (by decide)
    · exact r

theorem pc_succ {pc : UInt16} (h0 : 0x8000 ≤ pc) (h2 : pc ≤ 0xFFF0) :
    0x8000 ≤ pc + 1 ∧ 0x8000 ≤ pc + 2 := by
  constructor <;> bv_decide

theorem kSim_step {m : KS} {t : Plain} (h : KM rom m t) (ok : kOK rom m = true) :
    KM rom (kStep rom m) (CPU.step.run t).2 := by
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
  obtain ⟨sR, sP, sM, sB⟩ := st
  have evS : evalS t K = eval K (b1Of t) (b2Of t) t.regs (loOf t K) (hiOf t K) (vOf t K) := rfl
  have stepRegs : (kStep rom m).regs = (kEff rom m).regs := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sR, evS, ePc, stepRegs, effE]
  · rw [sR, evS, eS, stepRegs, effE]
  · rw [sR, evS, eP, stepRegs, effE]
  · intro c
    rw [sR, evS, stepRegs, effE]
    by_cases r : (readsA K || writesA K) = true
    · simp only [r, ↓reduceIte] at eA; exact eA
    · simp only [r, Bool.false_eq_true, ↓reduceIte] at eA
      have kk : m.ka = true := by
        simp only [kStep, hK, Bool.or_eq_true] at c
        rcases c with c | c
        · exact c
        · simp [c] at r
      rw [eA.1, eA.2]; exact h.a kk
  · intro c
    rw [sR, evS, stepRegs, effE]
    by_cases r : (readsX K || writesX K) = true
    · simp only [r, ↓reduceIte] at eX; exact eX
    · simp only [r, Bool.false_eq_true, ↓reduceIte] at eX
      have kk : m.kx = true := by
        simp only [kStep, hK, Bool.or_eq_true] at c
        rcases c with c | c
        · exact c
        · simp [c] at r
      rw [eX.1, eX.2]; exact h.x kk
  · intro c
    rw [sR, evS, stepRegs, effE]
    by_cases r : (readsY K || writesY K) = true
    · simp only [r, ↓reduceIte] at eY; exact eY
    · simp only [r, Bool.false_eq_true, ↓reduceIte] at eY
      have kk : m.ky = true := by
        simp only [kStep, hK, Bool.or_eq_true] at c
        rcases c with c | c
        · exact c
        · simp [c] at r
      rw [eY.1, eY.2]; exact h.y kk
  · intro i ki
    have := writes_agree (kEff rom m).wr t.ram m.ram m.kn sa sk (fun j kj => h.ram j kj) i ki
    rw [sM, evS, eW, ← effE]
    exact this
  · intro u hu; rw [sP]; exact h.code u hu
  · rw [sB, h.bad]

/-! ## Runs -/

/-- `n` machine steps. -/
def kRun : Nat → KS → KS
  | 0, m => m
  | n + 1, m => kRun n (kStep rom m)

/-- `n` checked steps, none at `stop`, ending at `stop`. -/
def kChk (stop : UInt16) : Nat → KS → Bool
  | 0, m => m.regs.pc == stop
  | n + 1, m => kOK rom m && m.regs.pc != stop && kChk stop n (kStep rom m)

theorem kSim_runTo (stop : UInt16) : ∀ (n : Nat) (m : KS) (t : Plain), KM rom m t →
    kChk rom stop n m = true →
    KM rom (kRun rom n m) ((CPU.runTo (σ := Plain) stop n).run t).2 ∧ (kRun rom n m).regs.pc = stop := by
  intro n
  induction n with
  | zero =>
    intro m t h c
    simp only [kChk, beq_iff_eq] at c
    exact ⟨h, c⟩
  | succ n ih =>
    intro m t h c
    simp only [kChk, Bool.and_eq_true, bne_iff_ne, ne_eq] at c
    obtain ⟨⟨o, p⟩, r⟩ := c
    have tp : t.regs.pc ≠ stop := by rw [h.pc]; exact p
    rw [runTo_succ stop n t tp]
    exact ih (kStep rom m) _ (kSim_step rom h o) r

end Smb.Routine.ParserSlice
