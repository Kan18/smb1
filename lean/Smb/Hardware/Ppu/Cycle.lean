import Smb.Hardware.Ppu.Access

/-!
# Bus cycles: `Spec.WriteOk`, `Spec.TickOk`, `Spec.ReadOk`
-/
namespace Smb.Hardware.Ppu
open Smb NES
set_option maxRecDepth 20000

theorem tv_of_qv' {y z : NES} (e : qv z = qv y) : tv z = { tv y with ctrl := z.ctrl } := by
  simp only [qv, pk, Prod.mk.injEq] at e
  obtain ⟨⟨e1, e2, _⟩, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18⟩ := e
  simp only [tv, e1, e2, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]

/-- What an access does: keeps the invariant, and changes the view by `acc`. -/
def AccOk (k : Kind) (B m : NES) : Prop := PpuOk B → PpuOk m ∧ tv m = acc k (tv B)

theorem regW_ok (B : NES) (a : UInt16) (b : UInt8) (h : PpuOk B) :
    PpuOk (ppuRegWrite B a b) ∧
    tv (ppuRegWrite B a b) = if a &&& 7 = 0 ∧ B.dead = 0 then { tv B with ctrl := b } else tv B := by
  by_cases h1 : a &&& 7 = 1
  · obtain ⟨u, e⟩ := reg1_eq B a b h1
    rw [e]
    obtain ⟨r1, r2⟩ := reg1W_ok B b u h
    refine ⟨r1, ?_⟩
    rw [r2, if_neg (by rw [h1]; simp)]
  · have q := regW_qv_ne1 B a b h1
    refine ⟨ok_qv h q, ?_⟩
    rw [tv_of_qv' q, regW_ctrl]
    split
    · rfl
    · rfl

theorem wmid_acc (B : NES) (a : UInt16) (b : UInt8) : AccOk (.write a b) B (Keep.wmid B a b) := by
  intro h
  unfold Keep.wmid
  by_cases h1 : a < 0x2000
  · simp only [h1, ↓reduceIte]
    have n : ¬ (0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 0 ∧ (tv B).dead = 0) := fun h => by
      have := h.1; revert this h1; generalize a = x; bv_decide
    have n2 : a ≠ 0x4014 := by intro e; rw [e] at h1; exact absurd h1 (by decide)
    refine ⟨ok_qv h rfl, ?_⟩
    simp only [acc, n, n2, ↓reduceIte, setRam]
    rfl
  · simp only [h1, ↓reduceIte]
    have hb : 0x2000 ≤ a := by revert h1; generalize a = x; bv_decide
    by_cases h2 : a < 0x4000
    · simp only [h2, ↓reduceIte]
      have n2 : a ≠ 0x4014 := by intro e; rw [e] at h2; exact absurd h2 (by decide)
      obtain ⟨r1, r2⟩ := regW_ok B a b h
      refine ⟨r1, ?_⟩
      rw [r2]
      simp only [acc, hb, h2, n2, true_and, ↓reduceIte]
      rfl
    · simp only [h2, ↓reduceIte]
      have n : ¬ (0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 0 ∧ (tv B).dead = 0) := fun h => h2 h.2.1
      by_cases h3 : a = 0x4014
      · subst h3
        simp only [beq_self_eq_true, ↓reduceIte]
        refine ⟨ok_pk h rfl id Or.inl, ?_⟩
        simp only [acc, n, ↓reduceIte]
        rfl
      · have h3' : (a == 0x4014) = false := by simpa using h3
        simp only [h3', Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · repeat' split
          all_goals exact ok_qv h rfl
        · simp only [acc, n, h3, ↓reduceIte]
          repeat' split
          all_goals rfl

theorem regR_acc (B : NES) (a : UInt16) (hb : 0x2000 ≤ a) (h2 : a < 0x4000) :
    AccOk (.read a) B (ppuRegRead B a).2 := by
  intro h
  obtain ⟨q1, q2, q3, q4, q5⟩ := ppuRegRead_qv B a
  simp only [Prod.mk.injEq] at q5
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := q5
  simp only [pk, Prod.mk.injEq] at q1
  obtain ⟨p1, p2, _⟩ := q1
  by_cases hr : a &&& 7 = 2
  · obtain ⟨v1, v2⟩ := q3 hr
    refine ⟨ok_pk h (ppuRegRead_qv B a).1
      (fun v => by rw [v1] at v; exact absurd v (by decide))
      (fun v => by
        rw [v2] at v
        rcases Bool.or_eq_true _ _ |>.mp v with v | v
        · exact Or.inl v
        · right; rw [p1]; simpa using v), ?_⟩
    simp only [acc, hb, h2, hr, and_self, ↓reduceIte, tv, v1, v2, p1, p2, c1, c2, c3, c4, c5, c6, c7, c8, q2]
  · obtain ⟨v1, v2⟩ := q4 hr
    refine ⟨ok_pk h (ppuRegRead_qv B a).1
      (fun v => by rw [v1] at v; exact v) (fun v => by rw [v2] at v; exact Or.inl v), ?_⟩
    simp only [acc, hr, and_false, ↓reduceIte, tv, v1, v2, p1, p2, c1, c2, c3, c4, c5, c6, c7, c8, q2]

theorem rmid_acc (B : NES) (a : UInt16) : AccOk (.read a) B (Keep.rmid B a).2 := by
  intro h
  unfold Keep.rmid
  by_cases h1 : a < 0x2000
  · have n : ¬ (0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 2) := fun h => by
      have := h.1; revert this h1; generalize a = x; bv_decide
    simp only [h1, ↓reduceIte, acc, n]
    exact ⟨h, trivial⟩
  · simp only [h1, ↓reduceIte]
    have hb : 0x2000 ≤ a := by revert h1; generalize a = x; bv_decide
    by_cases h2 : a < 0x4000
    · simp only [h2, ↓reduceIte]
      exact regR_acc B a hb h2 h
    · have n : ¬ (0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 2) := fun h => h2 h.2.1
      simp only [h2, ↓reduceIte]
      have ha : acc (.read a) (tv B) = tv B := by simp only [acc, n, ↓reduceIte]
      rw [ha]
      repeat' split
      all_goals exact ⟨ok_qv h rfl, rfl⟩

/-! ## The cycle -/

/-- The NMI sample of `endCycle`. -/
def nmiU (s : NES) : NES :=
  let line := s.vbl && s.ctrl &&& 0x80 != 0
  { s with nmiPolled := s.nmiPending, nmiPending := s.nmiPending || (line && !s.nmiLine), nmiLine := line }

theorem endCycle_eq (m : NES) : endCycle m = advancePpu (nmiU (advancePpu m 1)) 1 := rfl

theorem begin_ex (s : NES) (h : PpuOk s) :
    ∃ s1, beginCycle s = advancePpu s1 1 ∧ PpuOk s1 ∧ tv s1 = { tv s with cyc := s.cyc + 1 } := by
  refine ⟨_, rfl, ?_, ?_⟩
  · split
    · exact ok_pk h rfl id Or.inl
    · exact ok_pk h rfl id Or.inl
  · split
    · rfl
    · rfl

theorem cycle (s m : NES) (k : Kind) (ha : AccOk k (beginCycle s) m) (h : PpuOk s) :
    PpuOk (endCycle m) ∧ CycK k (tv s) (tv (endCycle m)) := by
  obtain ⟨s1, e1, o1, t1⟩ := begin_ex s h
  obtain ⟨-, o2, d1⟩ := dotOk_holds s1 o1
  rw [← e1] at o2 d1
  obtain ⟨o3, t3⟩ := ha o2
  obtain ⟨-, o4, d2⟩ := dotOk_holds m o3
  have o5 : PpuOk (nmiU (advancePpu m 1)) := ok_pk o4 rfl id Or.inl
  obtain ⟨-, o6, d3⟩ := dotOk_holds _ o5
  rw [endCycle_eq]
  refine ⟨o6, tv (beginCycle s), tv (advancePpu m 1), ?_, ?_, ?_⟩
  · rw [t1] at d1; exact d1
  · rw [t3] at d2; exact d2
  · exact d3

theorem writeOk_holds : Spec.WriteOk := by
  intro s a b h
  rw [Keep.wrS_eq]
  apply cycle s _ _ _ h
  intro hb
  have hb' : PpuOk { beginCycle s with bus := b, padRead := 0 } := ok_qv hb rfl
  obtain ⟨r1, r2⟩ := wmid_acc _ a b hb'
  exact ⟨r1, r2⟩

theorem tickOk_holds : Spec.TickOk := by
  intro s h
  exact cycle s (beginCycle s) .idle (fun hb => ⟨hb, rfl⟩) h

theorem rfin_ok (s : NES) (a : UInt16) (p : UInt8 × NES) (ha : AccOk (.read a) (beginCycle s) p.2)
    (h : PpuOk s) : PpuOk (Keep.rfin a p).2 ∧ CycK (.read a) (tv s) (tv (Keep.rfin a p).2) := by
  have c := cycle s { p.2 with bus := p.1, padRead := if a == 0x4016 then 1 else if a == 0x4017 then 2 else 0 }
    (.read a) (fun hb => by obtain ⟨r1, r2⟩ := ha hb; exact ⟨ok_qv r1 rfl, r2⟩) h
  unfold Keep.rfin
  dsimp only
  split
  · exact ⟨ok_qv c.1 rfl, c.2⟩
  · exact c

/-- A read cycle (no DMA involved). -/
theorem readCycle_ok (s : NES) (a : UInt16) (h : PpuOk s) :
    PpuOk (readCycle s a).2 ∧ CycK (.read a) (tv s) (tv (readCycle s a).2) := by
  rw [Keep.readCycle_eq]
  exact rfin_ok s a _ (rmid_acc _ a) h

theorem readOk_holds : Spec.ReadOk := by
  intro s a h hd
  have e : rdS s a = readCycle s a := by simp only [rdS, hd, Bool.false_eq_true, ↓reduceIte]
  rw [e]
  exact readCycle_ok s a h

end Smb.Hardware.Ppu
