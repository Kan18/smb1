import Smb.Sim.Reader.Record

/-!
# R2: the whole UpdateScreen call at `$80C3`, from `Committed`, on `Mach δ`, for every device

* `chain_run`: by induction on `Chain`, from the loop head `$8EDD` with the pointer at offset `i` of buffer
  `b ∈ {$301, $341}` to the loop head with the pointer at the chain's end `n` (`n ≤ $400`), one `record_chain` per
  record. RAM stays equal to the start RAM outside `$00`, `$01`, `$0778`, `$01F8`-`$01FA` (`Frm`); `$0778` keeps
  every bit but bit 2 and stays below `$80`.
* `term_run`: at a zero header byte, `ldx $2002`, `ldy #0`, `lda ($00),y`, `bne` not taken, `sta $2005` twice,
  `rts` to `$80C6` (7 instructions; the `rts` reads `$01FB`/`$01FC`, which no record touches).
* `entry_step`: the `jsr $8EDD` at `$80C3` (S `$FC` → `$FA`, `$01FC`/`$01FB` := `$80`/`$C5`). Code fact `CC`,
  from `romB` by `cc_of_code`; the reader's bytes are R1's `RC`.
* `call_run`: the three composed on `Mach`; `leaf_updateScreen`: the same as a `LeafOk` at `$80C3`, S `$FC`,
  depth 3, footprint `$00`, `$01`, `$0778` (`usF`), from `USPre lim1 lim2` to `USPost`. The `At`/`Core` ↔ `MS`
  conversion is inside it (`At` gives `MS` with `t.p.regs`, and `Code romB` gives `RC`/`CC`).
* `committed_call`: both buffers (read or not) keep chain and offset through the call;
  `committed_clear1`/`committed_clear2`: the shell's clear at `$80D5`-`$80DB` keeps `Committed`.

The pointer set-up at `$80B6`-`$80C2` is not in the leaf: `USPre` assumes `$00/$01 = $0301` with `$0773 = 0`, or
`$0341` with `$0773 = 6`.
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim Smb.Committed

/-! ## Chains: offsets and reads -/

theorem recSize_ge (c : UInt8) : 3 ≤ recSize c := by unfold recSize; split <;> omega

theorem chain_le {m : Ram} {b : UInt16} {i n : Nat} (h : Chain m b i n) : i ≤ n := by
  induction h with
  | stop _ => exact Nat.le_refl _
  | @cons i n _ _ _ ih => have := recSize_ge (m (b + i.toUInt16 + 2)); omega

theorem toU16_add (i k : Nat) : (i + k).toUInt16 = i.toUInt16 + k.toUInt16 := by
  apply UInt16.toNat_inj.mp; simp [UInt16.toNat_add]

/-- A chain reads only the bytes at offsets `i`..`n` of its buffer. -/
theorem chain_congr {m m' : Ram} {b : UInt16} {i n : Nat} (h : Chain m b i n)
    (he : ∀ j, i ≤ j → j ≤ n → m' (b + j.toUInt16) = m (b + j.toUInt16)) : Chain m' b i n := by
  induction h with
  | stop hz => exact .stop (by rw [he _ (Nat.le_refl _) (Nat.le_refl _)]; exact hz)
  | @cons i n hz hl rest ih =>
    have hle := chain_le rest
    have h3 := recSize_ge (m (b + i.toUInt16 + 2))
    have e2 : m' (b + i.toUInt16 + 2) = m (b + i.toUInt16 + 2) := by
      have := he (i + 2) (by omega) (by omega)
      rw [toU16_add, ← UInt16.add_assoc] at this; exact this
    refine .cons (by rw [he i (Nat.le_refl _) (by omega)]; exact hz) (by rw [e2]; exact hl) ?_
    rw [e2]
    exact ih (fun j h1 h2 => he j (by omega) h2)

/-! ## The frame of the traversal -/

/-- `R` equals `m` except at the cells the reader writes after the call: `$00`, `$01`, `$0778`, `$01F8`-`$01FA`. -/
def Frm (m R : Ram) : Prop :=
  ∀ i : UInt16, i ≠ 0 → i ≠ 1 → i ≠ 0x778 → i ≠ 0x1F8 → i ≠ 0x1F9 → i ≠ 0x1FA → R i = m i

theorem bufAddr {b : UInt16} (hb : b = 0x301 ∨ b = 0x341) {j : Nat} (hj : j ≤ 0x402) :
    let A := b + j.toUInt16
    A ≠ 0 ∧ A ≠ 1 ∧ A ≠ 0x778 ∧ A ≠ 0x1F8 ∧ A ≠ 0x1F9 ∧ A ≠ 0x1FA ∧ A ≠ 0x1FB ∧ A ≠ 0x1FC ∧ A ≤ 0x7FD ∧
      0x300 ≤ A ∧ A ≤ 0x743 := by
  have hju : j.toUInt16 ≤ 0x402 := by rw [UInt16.le_iff_toNat_le]; simp; omega
  rcases hb with rfl | rfl <;> (revert hju; generalize j.toUInt16 = u; intro hju; simp only []; bv_decide)

theorem frm_at {m R : Ram} (hF : Frm m R) {b : UInt16} (hb : b = 0x301 ∨ b = 0x341) {j : Nat} (hj : j ≤ 0x402) :
    R (b + j.toUInt16) = m (b + j.toUInt16) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, -⟩ := bufAddr hb hj
  exact hF _ a0 a1 a2 a3 a4 a5

theorem recRam_778b (ram : Ram) (P : UInt16) : recRam ram P 0x778 &&& 0xFB = ram 0x778 &&& 0xFB := by
  simp only [recRam, upd]
  simp only [show (0x778 : UInt16) ≠ 1 by decide, show (0x778 : UInt16) ≠ 0 by decide, ite_true, ite_false]
  generalize ram 0x778 = v; generalize ram (P + 2) = c
  split <;> bv_decide

variable {δ : Type} [Device δ]

set_option maxHeartbeats 1000000 in
/-- **The traversal.** From the loop head with the pointer at offset `i` of a chain of `m` ending at `n`, the
reader comes to the loop head with the pointer at offset `n`. RAM stays equal to `m` outside `$00`, `$01`,
`$0778` and `$01F8`-`$01FA`; `$0778` keeps every bit but bit 2 and stays below `$80`. -/
theorem chain_run {prg : Ram} (hc : RC prg) (m : Ram) {b : UInt16} (hb : b = 0x301 ∨ b = 0x341) :
    ∀ {i n : Nat}, Chain m b i n → n ≤ 0x400 → ∀ {t : Mach δ} {a x y p : UInt8} {R : Ram},
      MS prg t ⟨0x8EDD, a, x, y, 0xFA, p⟩ R → p &&& 4 ≠ 0 →
      R 0 = (b + i.toUInt16).toUInt8 → R 1 = ((b + i.toUInt16) >>> 8).toUInt8 → R 0x778 &&& 0x80 = 0 →
      Frm m R →
      ∃ N a' x' y' p' R', p' &&& 4 ≠ 0 ∧ MS prg (Mach.run N t) ⟨0x8EDD, a', x', y', 0xFA, p'⟩ R' ∧
        R' 0 = (b + n.toUInt16).toUInt8 ∧ R' 1 = ((b + n.toUInt16) >>> 8).toUInt8 ∧
        R' 0x778 &&& 0x80 = 0 ∧ R' 0x778 &&& 0xFB = R 0x778 &&& 0xFB ∧ Frm m R' ∧
        ∀ j, j < N → Good t j ∧ inReader (pcAt t j) = true ∧ (Mach.run j t).p.bad = false := by
  intro i n hch
  induction hch with
  | stop _ =>
    intro _ t a x y p R h hi h0 h1 h7 hF
    exact ⟨0, a, x, y, p, R, hi, h, h0, h1, h7, rfl, hF, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | @cons i n hz hl rest ih =>
    intro hn t a x y p R h hi h0 h1 h7 hF
    have hle := chain_le rest
    have h3 := recSize_ge (m (b + i.toUInt16 + 2))
    have ez : R (b + i.toUInt16) = m (b + i.toUInt16) := frm_at hF hb (by omega)
    have el : R (b + i.toUInt16 + 2) = m (b + i.toUInt16 + 2) := by
      have := frm_at hF hb (j := i + 2) (by omega)
      rw [toU16_add, ← UInt16.add_assoc] at this; exact this
    obtain ⟨N1, a1, x1, y1, p1, -, hi1, hm1, e0, e1, hall1⟩ :=
      record_chain hc h hi b hb i (by omega) h0 h1 (by rw [ez]; exact hz) (by rw [el]; exact hl) h7
    rw [el] at e0 e1
    have hF1 : Frm m (recRam R (b + i.toUInt16)) := by
      intro k k0 k1 k2 k3 k4 k5
      rw [recRam_frame _ _ _ k0 k1 k2 k3 k4 k5]; exact hF k k0 k1 k2 k3 k4 k5
    obtain ⟨N2, a2, x2, y2, p2, R2, hi2, hm2, f0, f1, f7, f7b, hF2, hall2⟩ :=
      ih hn hm1 hi1 e0 e1 (recRam_778 _ _ h7) hF1
    refine ⟨N1 + N2, a2, x2, y2, p2, R2, hi2, by rw [mach_run_add]; exact hm2, f0, f1, f7,
      by rw [f7b, recRam_778b], hF2, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j N1 with hj1 | hj1
    · obtain ⟨g, d, -, bd⟩ := hall1 j hj1
      exact ⟨g, d, bd⟩
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj1
      obtain ⟨g, d, bd⟩ := hall2 e (by omega)
      exact ⟨(good_add t N1 e).mpr g, by rw [pcAt_add]; exact d, by rw [mach_run_add]; exact bd⟩

/-! ## The terminator: `$8EE0` to the `rts` at `$8EEC`, back to `$80C6` -/

theorem nz_zero (p : UInt8) : (nz p 0 &&& (2 : UInt8) = 0) ↔ False := by
  simp only [nz, CPU.FN, CPU.FZ, iff_false]; bv_decide

set_option maxHeartbeats 2000000 in
theorem term_body (prg : Ram) (hc : RC prg) (a x y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (Q : UInt16)
    (h0 : R 0 = Q.toUInt8) (h1 : R 1 = (Q >>> 8).toUInt8) (hz : R Q = 0) (hQ : Q ≤ 0x7FD)
    (hs1 : R 0x1FB = 0xC5) (hs2 : R 0x1FC = 0x80) :
    ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inReader 6 ⟨0x8EE0, a, x, y, 0xFA, p⟩ R = some (⟨0x80C6, a', x, 0, 0xFC, p'⟩, R) := by
  have l0 : Q < 8192 := by revert hQ; bv_decide
  have l1 : Q &&& 2047 = Q := by revert hQ; bv_decide
  have l2 : Q ≤ 7936 := by revert hQ; bv_decide
  rc
  refine ⟨?a1, ?p1, ?f, ?r⟩
  case r =>
    nx [cE0, cE1]
    nx [cE2, cE3, h0, h1, l0, l1, l2, hz]
    nx [cE4, cE5, nz_zero]
    nx [cE6, cE7, cE8]
    nx [cE9, cEA, cEB]
    nx [cEC, hs1, hs2]
    rfl
  case f => simp [nz_4, hi]

/-! ## The call: `jsr $8EDD` at `$80C3` -/

/-- The call's code bytes, `$80C3`-`$80C5` (`20 DD 8E`). -/
def CC (prg : Ram) : Prop := prg 0x00C3 = 0x20 ∧ prg 0x00C4 = 0xDD ∧ prg 0x00C5 = 0x8E

theorem romB_call : (romB 0x80C3 == 0x20 && romB 0x80C4 == 0xDD && romB 0x80C5 == 0x8E) = true := by native_decide

theorem cc_of_code {prg : Ram} (h : ∀ a : UInt16, 0x8000 ≤ a → prg (a &&& 0x7FFF) = romB a) : CC prg := by
  have hb := romB_call
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨(h 0x80C3 (by decide)).trans hb.1.1, (h 0x80C4 (by decide)).trans hb.1.2, (h 0x80C5 (by decide)).trans hb.2⟩

def callDom (a : UInt16) : Bool := a == 0x80C3 || inReader a

theorem entry_step (prg : Ram) (hcc : CC prg) (a x y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg callDom 1 ⟨0x80C3, a, x, y, 0xFC, p⟩ R =
      some (⟨0x8EDD, a, x, y, 0xFA, p⟩, upd (upd R 0x1FC 0x80) 0x1FB 0xC5) := by
  obtain ⟨c0, c1, c2⟩ := hcc
  nx [c0, c1, c2]
  rfl

/-- `ldx $2002` at `$8EDD`, then the terminator: from the loop head at a zero header byte, back to `$80C6`. -/
theorem term_run {prg : Ram} (hc : RC prg) {t : Mach δ} {a x y p : UInt8} {R : Ram}
    (h : MS prg t ⟨0x8EDD, a, x, y, 0xFA, p⟩ R) (hi : p &&& 4 ≠ 0) (Q : UInt16)
    (h0 : R 0 = Q.toUInt8) (h1 : R 1 = (Q >>> 8).toUInt8) (hz : R Q = 0) (hQ : Q ≤ 0x7FD)
    (hs1 : R 0x1FB = 0xC5) (hs2 : R 0x1FC = 0x80) :
    ∃ a' x' p' : UInt8, p' &&& 4 ≠ 0 ∧ MS prg (Mach.run 7 t) ⟨0x80C6, a', x', 0, 0xFC, p'⟩ R ∧
      ∀ j, j < 7 → Good t j ∧ inReader (pcAt t j) = true ∧ (Mach.run j t).p.bad = false := by
  have hc' := hc
  rc
  obtain ⟨v, hm1, g0⟩ := ms_load h (by show (0x8000 : UInt16) ≤ 0x8EDD; decide)
    (by show (0x8EDD : UInt16) ≤ 0xFFF0; decide) (by show (0x8EDD : UInt16) ≠ 0x90CC; decide) hi (by simp [cDD, rmwAbs])
    (by simp [cDD, rmwAbsX]) (by simp [cDD, decode, anyLoad])
    (by simp [cDD, cDE, cDF, decode, loadOkState, base])
  have e : (eval (decode (prg (0x8EDD &&& 0x7FFF))) 0 0 ⟨0x8EDD, a, x, y, 0xFA, p⟩ 0 0 v).regs =
      ⟨0x8EE0, a, v, y, 0xFA, nz p v⟩ := by
    simp [cDD, decode, eval, Mode.size]
  rw [e] at hm1
  obtain ⟨a', p', hi', hr⟩ := term_body prg hc' a v y (nz p v) R (nz_i _ _ hi) Q h0 h1 hz hQ hs1 hs2
  obtain ⟨hmn, hall⟩ := ms_run 6 hm1 hr
  refine ⟨a', v, p', hi', hmn, fun j hj => ?_⟩
  cases j with
  | zero => exact ⟨g0, by show inReader t.p.regs.pc = true; rw [h.regs]; rfl, h.bad⟩
  | succ j =>
    obtain ⟨gj, dj, bj⟩ := hall j (by omega)
    refine ⟨by rw [show j + 1 = 1 + j by omega]; exact (good_add t 1 j).mpr gj, ?_, bj⟩
    rw [show j + 1 = 1 + j by omega, pcAt_add]; exact dj

theorem chain_end {m : Ram} {b : UInt16} {i n : Nat} (h : Chain m b i n) : m (b + n.toUInt16) = 0 := by
  induction h with
  | stop hz => exact hz
  | cons _ _ _ ih => exact ih

/-- **The whole call on `Mach`**: from `$80C3` (S = `$FC`) with the pointer at the start of a chain of buffer `b`,
the run reaches `$80C6` (S = `$FC`) with the pointer at the chain's terminator. RAM changes only at `$00`, `$01`,
`$0778` (bit 2 only; still below `$80`) and the stack bytes `$01F8`-`$01FC`. -/
theorem call_run {prg : Ram} (hc : RC prg) (hcc : CC prg) {t : Mach δ} {a x y p : UInt8} {ram : Ram}
    (h : MS prg t ⟨0x80C3, a, x, y, 0xFC, p⟩ ram) (hi : p &&& 4 ≠ 0) {b : UInt16} (hb : b = 0x301 ∨ b = 0x341)
    {n : Nat} (hch : Chain ram b 0 n) (hn : n ≤ 0x400) (h0 : ram 0 = b.toUInt8) (h1 : ram 1 = (b >>> 8).toUInt8)
    (h7 : ram 0x778 &&& 0x80 = 0) :
    ∃ N a' x' y' p' R', p' &&& 4 ≠ 0 ∧ MS prg (Mach.run N t) ⟨0x80C6, a', x', y', 0xFC, p'⟩ R' ∧
      R' 0 = (b + n.toUInt16).toUInt8 ∧ R' 1 = ((b + n.toUInt16) >>> 8).toUInt8 ∧
      R' 0x778 &&& 0x80 = 0 ∧ R' 0x778 &&& 0xFB = ram 0x778 &&& 0xFB ∧
      (∀ i : UInt16, i ≠ 0 → i ≠ 1 → i ≠ 0x778 → i ≠ 0x1F8 → i ≠ 0x1F9 → i ≠ 0x1FA → i ≠ 0x1FB → i ≠ 0x1FC →
        R' i = ram i) ∧
      ∀ j, j < N → Good t j ∧ callDom (pcAt t j) = true ∧ (Mach.run j t).p.bad = false := by
  -- the `jsr`
  have e1 := entry_step prg hcc a x y p ram hi
  obtain ⟨hm1, hall1⟩ := ms_run 1 h e1
  generalize hR0 : upd (upd ram 0x1FC 0x80) 0x1FB 0xC5 = R0 at hm1
  have r0 : ∀ i : UInt16, i ≠ 0x1FB → i ≠ 0x1FC → R0 i = ram i := by
    intro i a1 a2; rw [← hR0]; simp only [upd, a1, a2, ite_false]
  have hch0 : Chain R0 b 0 n := chain_congr hch (fun j _ hj => by
    obtain ⟨-, -, -, -, -, -, a6, a7, -⟩ := bufAddr hb (j := j) (by omega)
    exact r0 _ a6 a7)
  have z0 : (b + (0 : Nat).toUInt16) = b := by simp
  -- the records
  obtain ⟨N2, a2, x2, y2, p2, R2, hi2, hm2, f0, f1, f7, f7b, hF2, hall2⟩ :=
    chain_run hc R0 hb hch0 hn hm1 hi (by rw [z0, r0 0 (by decide) (by decide), h0])
      (by rw [z0, r0 1 (by decide) (by decide), h1]) (by rw [r0 _ (by decide) (by decide)]; exact h7)
      (fun _ _ _ _ _ _ _ => rfl)
  -- the terminator
  obtain ⟨-, -, -, -, -, -, -, -, hQ, -⟩ := bufAddr hb (j := n) (by omega)
  have hz : R2 (b + n.toUInt16) = 0 := by
    obtain ⟨a0, a1, a2', a3, a4, a5, a6, a7, -⟩ := bufAddr hb (j := n) (by omega)
    rw [hF2 _ a0 a1 a2' a3 a4 a5, r0 _ a6 a7]; exact chain_end hch
  have hs1 : R2 0x1FB = 0xC5 := by
    rw [hF2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← hR0]; simp [upd]
  have hs2 : R2 0x1FC = 0x80 := by
    rw [hF2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← hR0]; simp [upd]
  obtain ⟨a3, x3, p3, hi3, hm3, hall3⟩ := term_run hc hm2 hi2 _ f0 f1 hz hQ hs1 hs2
  refine ⟨1 + N2 + 7, a3, x3, 0, p3, R2, hi3, by rw [mach_run_add, mach_run_add]; exact hm3, f0, f1, f7,
    by rw [f7b, ← hR0]; simp [upd], fun i k0 k1 k2 k3 k4 k5 k6 k7 => by rw [hF2 i k0 k1 k2 k3 k4 k5, r0 i k6 k7],
    fun j hj => ?_⟩
  rcases Nat.lt_or_ge j 1 with hj1 | hj1
  · obtain ⟨g, d, bd⟩ := hall1 j hj1
    exact ⟨g, d, bd⟩
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj1
    rcases Nat.lt_or_ge e N2 with he | he
    · obtain ⟨g, d, bd⟩ := hall2 e he
      refine ⟨(good_add t 1 e).mpr g, ?_, by rw [mach_run_add]; exact bd⟩
      rw [pcAt_add]; simp [callDom, d]
    · obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le he
      obtain ⟨g, d, bd⟩ := hall3 f (by omega)
      refine ⟨by rw [← Nat.add_assoc]; exact (good_add t (1 + N2) f).mpr (by rw [mach_run_add]; exact g), ?_,
        by rw [← Nat.add_assoc, mach_run_add, mach_run_add]; exact bd⟩
      rw [← Nat.add_assoc, pcAt_add, mach_run_add]; simp [callDom, d]

/-! ## The leaf -/

/-- The buffer the selector picks: `$0341` for `$0773 = 6`, else `$0301`. -/
def selB (m : Ram) : UInt16 := if m 0x773 = 6 then 0x341 else 0x301

/-- The leaf's precondition: both buffers committed (limits at most `$400`), `$0778 < $80`, and the selector with
the pointer `sh2` sets up for it (`$80B6`-`$80C2`): `$0773 = 0` with `$00/$01 = $0301`, or `$0773 = 6` with
`$0341`. -/
def USPre (lim1 lim2 : Nat) (m : Ram) : Prop :=
  Committed lim1 lim2 m ∧ lim1 ≤ 0x400 ∧ lim2 ≤ 0x400 ∧ m 0x778 &&& 0x80 = 0 ∧
    ((m 0x773 = 0 ∧ m 0 = 0x01 ∧ m 1 = 0x03) ∨ (m 0x773 = 6 ∧ m 0 = 0x41 ∧ m 1 = 0x03))

/-- The footprint besides the stack: `$00`, `$01`, `$0778`. -/
def usF (a : UInt16) : Bool := a == 0 || a == 1 || a == 0x778

/-- The postcondition: `$0778` below `$80` with every bit but bit 2 kept, and the pointer at the selected chain's
terminator. -/
def USPost (x y : Ram) : Prop :=
  y 0x778 &&& 0x80 = 0 ∧ y 0x778 &&& 0xFB = x 0x778 &&& 0xFB ∧
    ∃ n, Chain x (selB x) 0 n ∧ y 0 = (selB x + n.toUInt16).toUInt8 ∧
      y 1 = ((selB x + n.toUInt16) >>> 8).toUInt8

theorem stack_of {a : UInt16} (h : ¬ stackArea 0xFC (3 + 2) a) :
    a ≠ 0x1F8 ∧ a ≠ 0x1F9 ∧ a ≠ 0x1FA ∧ a ≠ 0x1FB ∧ a ≠ 0x1FC := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact h ⟨by decide, by decide⟩)

/-- **R2: UpdateScreen from `$80C3`, for every device**, in `LeafOk` form (S = `$FC`, 3 stack bytes below the
return address: `$01F8`-`$01FC` in all). From `USPre`, the run reaches `$80C6` with no `bad` access, every
instruction good and at `$80C3` or a reader PC; RAM below `$800` differs from the entry RAM only at `$00`, `$01`,
`$0778` and `$01F8`-`$01FC`, and `USPost` holds. -/
theorem leaf_updateScreen (lim1 lim2 : Nat) : LeafOk 0x80C3 0xFC 3 callDom (USPre lim1 lim2) usF USPost := by
  rintro δ _ t ⟨hat, -, hP0⟩ k hk
  have hP : USPre lim1 lim2 t.p.ram := hP0
  obtain ⟨hcm, hl1, hl2, h7, hsel⟩ := hP
  have hsb : ∃ b n, b = selB t.p.ram ∧ (b = 0x301 ∨ b = 0x341) ∧ Chain t.p.ram b 0 n ∧ n ≤ 0x400 ∧
      t.p.ram 0 = b.toUInt8 ∧ t.p.ram 1 = (b >>> 8).toUInt8 := by
    rcases hsel with ⟨e, e0, e1⟩ | ⟨e, e0, e1⟩
    · obtain ⟨⟨ch, hle⟩, -⟩ := hcm
      exact ⟨0x301, _, by simp [selB, e], Or.inl rfl, ch, by omega, by rw [e0]; decide, by rw [e1]; decide⟩
    · obtain ⟨-, n, ch, hle, -⟩ := hcm
      exact ⟨0x341, n, by simp [selB, e], Or.inr rfl, ch, by omega, by rw [e0]; decide, by rw [e1]; decide⟩
  obtain ⟨b, n, hbe, hb, hch, hn, h0, h1⟩ := hsb
  have hcode : ∀ a : UInt16, 0x8000 ≤ a → t.p.prg (a &&& 0x7FFF) = romB a := hat.code
  have hregs : t.p.regs = ⟨0x80C3, t.p.regs.a, t.p.regs.x, t.p.regs.y, 0xFC, t.p.regs.p⟩ := by
    have e1 : t.p.regs.pc = 0x80C3 := hat.pc
    have e2 : t.p.regs.s = 0xFC := hat.sp
    revert e1 e2; generalize t.p.regs = r; intro e1 e2; cases r; simp_all
  have hms : MS t.p.prg t ⟨0x80C3, t.p.regs.a, t.p.regs.x, t.p.regs.y, 0xFC, t.p.regs.p⟩ t.p.ram :=
    ⟨hregs, rfl, rfl, hat.bad, hat.nmiOff⟩
  obtain ⟨N, a', x', y', p', R', hi', hmN, f0, f1, f7, f7b, hfr, hall⟩ :=
    call_run (rc_of_code hcode) (cc_of_code hcode) hms hat.i hb hch hn h0 h1 h7
  have hpcN : pcAt t N = 0x80C6 := by unfold pcAt; rw [hmN.regs]
  have hne : ∀ j, j < N → pcAt t j ≠ 0x80C6 := fun j hj e => by
    have := (hall j hj).2.1; rw [e] at this; exact absurd this (by decide)
  have hkN : k ≤ N := Nat.le_of_not_lt (fun hc => hk N hc (by rw [hpcN]; decide))
  refine ⟨?_, fun j hj => ⟨(hall j (by omega)).1, (hall j (by omega)).2.1⟩, fun hpc => ?_⟩
  · rcases Nat.lt_or_eq_of_le hkN with h | rfl
    · exact (hall k h).2.2
    · exact hmN.bad
  · have hkN' : k = N := by
      rcases Nat.lt_or_eq_of_le hkN with h | h
      · exact absurd (hpc.trans (by decide)) (hne k h)
      · exact h
    subst hkN'
    refine ⟨⟨by show (Mach.run k t).p.regs.pc = _; rw [hmN.regs]; rfl,
      fun a ha => by show (Mach.run k t).p.prg (a &&& 0x7FFF) = romB a; rw [hmN.prg]; exact hcode a ha,
      hmN.bad, by show (Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hmN.regs]; exact hi', hmN.nmi,
      by show (Mach.run k t).p.regs.s = _; rw [hmN.regs]⟩, ?_, ?_⟩
    · show USPost t.p.ram (Mach.run k t).p.ram
      rw [hmN.ram]; unfold USPost; rw [← hbe]
      exact ⟨f7, f7b, n, hch, f0, f1⟩
    · intro a _ hF hs
      show (Mach.run k t).p.ram a = t.p.ram a
      rw [hmN.ram]
      simp only [usF, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hF
      obtain ⟨⟨k0, k1⟩, k2⟩ := hF
      obtain ⟨s0, s1, s2, s3, s4⟩ := stack_of hs
      exact hfr a k0 k1 k2 s0 s1 s2 s3 s4

/-! ## Carrying `Committed` across the call and the shell's clear -/

theorem addr2 {j : Nat} (hj : j ≤ 0x402) :
    (0x341 : UInt16) + j.toUInt16 ≠ 0x300 ∧ (0x341 : UInt16) + j.toUInt16 ≠ 0x301 ∧
      (0x341 : UInt16) + j.toUInt16 ≠ 0x773 := by
  have hju : j.toUInt16 ≤ 0x402 := by rw [UInt16.le_iff_toNat_le]; simp; omega
  revert hju; generalize j.toUInt16 = u; intro hju; bv_decide

theorem addr1 {j : Nat} (hj : j ≤ 0x3E) :
    (0x301 : UInt16) + j.toUInt16 ≠ 0x340 ∧ (0x301 : UInt16) + j.toUInt16 ≠ 0x341 ∧
      (0x301 : UInt16) + j.toUInt16 ≠ 0x773 := by
  have hju : j.toUInt16 ≤ 0x3E := by rw [UInt16.le_iff_toNat_le]; simp; omega
  revert hju; generalize j.toUInt16 = u; intro hju; bv_decide

/-- Buffer 1 reads only `$0300`-`$0743`. -/
theorem buf1_keep {lim1 : Nat} {x y : Ram} (hl : lim1 ≤ 0x400) (h : ∀ a : UInt16, 0x300 ≤ a → a ≤ 0x743 → y a = x a)
    (hx : Buf1 lim1 x) : Buf1 lim1 y := by
  obtain ⟨ch, hle⟩ := hx
  have e : y 0x300 = x 0x300 := h _ (by decide) (by decide)
  rw [Buf1, e]
  refine ⟨chain_congr ch (fun j _ hj => ?_), hle⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, a1, a2⟩ := bufAddr (b := 0x301) (Or.inl rfl) (j := j) (by omega)
  exact h _ a1 a2

/-- Buffer 2 reads only `$0300`-`$0743`. -/
theorem buf2_keep {lim2 : Nat} {x y : Ram} (hl : lim2 ≤ 0x400) (h : ∀ a : UInt16, 0x300 ≤ a → a ≤ 0x743 → y a = x a)
    (hx : Buf2 lim2 x) : Buf2 lim2 y := by
  obtain ⟨n, ch, hle, h40⟩ := hx
  have e : y 0x340 = x 0x340 := h _ (by decide) (by decide)
  refine ⟨n, chain_congr ch (fun j _ hj => ?_), hle, by rw [e]; exact h40⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, a1, a2⟩ := bufAddr (b := 0x341) (Or.inr rfl) (j := j) (by omega)
  exact h _ a1 a2

/-- **Both buffers (the one read and the one not read) keep their chains and offsets through the call**: the leaf
writes nothing in `$0300`-`$0743`. Stated with `LeafOk`'s frame clause, as `LeafKeeps2` uses it. -/
theorem committed_call {lim1 lim2 : Nat} (x y : Ram) (hx : USPre lim1 lim2 x)
    (hfr : ∀ a : UInt16, a < 0x800 → usF a = false → ¬ stackArea 0xFC (3 + 2) a → y a = x a) :
    Committed lim1 lim2 y := by
  obtain ⟨⟨b1, b2⟩, hl1, hl2, -⟩ := hx
  have h : ∀ a : UInt16, 0x300 ≤ a → a ≤ 0x743 → y a = x a := by
    intro a h1 h2
    refine hfr a (UInt16.lt_iff_toNat_lt.mpr (by have := UInt16.le_iff_toNat_le.mp h2; simp at this ⊢; omega)) ?_ ?_
    · simp only [usF, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> (intro e; subst e; revert h1 h2; decide)
    · intro ⟨_, hs⟩
      have : (0x300 : UInt16).toNat ≤ a.toNat := UInt16.le_iff_toNat_le.mp h1
      simp at this hs; omega
  exact ⟨buf1_keep hl1 h b1, buf2_keep hl2 h b2⟩

/-- **The shell's clear of buffer 1** (`$0773 ≠ 6`: `$0300`, `$0301`, `$0773` := 0): both buffers stay committed,
buffer 1 with offset 0, buffer 2 with its chain and offset. -/
theorem committed_clear1 {lim1 lim2 : Nat} {x y : Ram} (hx : Committed lim1 lim2 x) (hl2 : lim2 ≤ 0x400)
    (e0 : y 0x300 = 0) (e1 : y 0x301 = 0)
    (ho : ∀ a : UInt16, a ≠ 0x300 → a ≠ 0x301 → a ≠ 0x773 → y a = x a) : Committed lim1 lim2 y := by
  obtain ⟨-, n, ch, hle, h40⟩ := hx
  refine ⟨⟨by rw [e0]; exact .stop (by simpa using e1), by rw [e0]; simp⟩, n, chain_congr ch (fun j _ hj => ?_), hle,
    by rw [ho 0x340 (by decide) (by decide) (by decide)]; exact h40⟩
  obtain ⟨a1, a2, a3⟩ := addr2 (j := j) (by omega)
  exact ho _ a1 a2 a3

/-- **The shell's clear of buffer 2** (`$0773 = 6`: `$0340`, `$0341`, `$0773` := 0): both buffers stay committed,
buffer 2 with offset 0, buffer 1 with its chain and offset. Needs `lim1 ≤ $3E`, so that buffer 1's chain stays below
`$0340`. -/
theorem committed_clear2 {lim1 lim2 : Nat} {x y : Ram} (hx : Committed lim1 lim2 x) (hl1 : lim1 ≤ 0x3E)
    (e0 : y 0x340 = 0) (e1 : y 0x341 = 0)
    (ho : ∀ a : UInt16, a ≠ 0x340 → a ≠ 0x341 → a ≠ 0x773 → y a = x a) : Committed lim1 lim2 y := by
  obtain ⟨⟨ch, hle⟩, -⟩ := hx
  have e : y 0x300 = x 0x300 := ho _ (by decide) (by decide) (by decide)
  refine ⟨⟨?_, by rw [e]; exact hle⟩, 0, .stop (by simpa using e1), Nat.zero_le _, Or.inl (by rw [e0]; rfl)⟩
  rw [e]
  refine chain_congr ch (fun j _ hj => ?_)
  obtain ⟨a1, a2, a3⟩ := addr1 (j := j) (by omega)
  exact ho _ a1 a2 a3

end Smb.Sim.Reader
