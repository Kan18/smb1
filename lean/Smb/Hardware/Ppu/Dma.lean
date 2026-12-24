import Smb.Hardware.Ppu.Cycle

/-!
# The sprite DMA: `Spec.ReadDmaOk`
-/
namespace Smb.Hardware.Ppu
open Smb NES
set_option maxRecDepth 20000

theorem chain_append {l1 l2 : List Kind} {v v1 v' : TV} (h1 : Chain l1 v v1) (h2 : Chain l2 v1 v') :
    Chain (l1 ++ l2) v v' := by
  induction h1 with
  | nil => exact h2
  | cons c _ ih => exact Chain.cons c (ih h2)

theorem dot_keep {v v' : TV} (h : Dot v v') : v'.cyc = v.cyc ∧ v'.dmaPage = v.dmaPage := by
  unfold Dot at h
  dsimp only at h
  split at h
  · subst h; exact ⟨rfl, rfl⟩
  split at h
  · subst h; exact ⟨rfl, rfl⟩
  split at h
  · rcases h with h | h <;> (subst h; exact ⟨rfl, rfl⟩)
  split at h
  · subst h; exact ⟨rfl, rfl⟩
  · subst h; exact ⟨rfl, rfl⟩

theorem acc_cyc (k : Kind) (v : TV) : (acc k v).cyc = v.cyc := by
  cases k <;> simp only [acc] <;> (repeat' split) <;> rfl

theorem cyc_keep {k : Kind} {v v' : TV} (hk : ∀ v, (acc k v).dmaPage = v.dmaPage) (h : CycK k v v') :
    v'.cyc = v.cyc + 1 ∧ v'.dmaPage = v.dmaPage := by
  obtain ⟨v1, v2, d1, d2, d3⟩ := h
  have k1 := dot_keep d1
  have k2 := dot_keep d2
  have k3 := dot_keep d3
  simp only [nmiSample] at k3
  rw [acc_cyc] at k2
  rw [hk] at k2
  exact ⟨by rw [k3.1, k2.1, k1.1], by rw [k3.2, k2.2, k1.2]⟩

theorem cyc_keepS {k : Kind} {s s' : NES} (hk : ∀ v, (acc k v).dmaPage = v.dmaPage)
    (h : CycK k (tv s) (tv s')) : s'.cyc = s.cyc + 1 ∧ s'.dmaPage = s.dmaPage := cyc_keep hk h

theorem acc_read_page (a : UInt16) (v : TV) : (acc (.read a) v).dmaPage = v.dmaPage := by
  simp only [acc]; split <;> rfl

theorem acc_2004 (b : UInt8) (v : TV) : acc (.write 0x2004 b) v = v := by
  simp only [acc]
  rw [if_neg (fun e => absurd e.2.2.1 (by decide)), if_neg (by decide)]

/-- The `$2004` write cycle of the DMA. -/
theorem w2004_ok (s : NES) (b : UInt8) (h : PpuOk s) :
    PpuOk (endCycle { ppuRegWrite (beginCycle s) 0x2004 b with bus := b, padRead := 0 }) ∧
    CycK (.write 0x2004 b) (tv s) (tv (endCycle { ppuRegWrite (beginCycle s) 0x2004 b with bus := b, padRead := 0 })) := by
  apply cycle s _ _ _ h
  intro hb
  obtain ⟨r1, r2⟩ := regW_ok (beginCycle s) 0x2004 b hb
  refine ⟨ok_qv r1 rfl, ?_⟩
  rw [acc_2004]
  refine (tv_of_qv (y := ppuRegWrite (beginCycle s) 0x2004 b) rfl rfl).trans ?_
  rw [r2, if_neg]
  intro e; exact absurd e.1 (by decide)

theorem go_ok (a : UInt16) : ∀ (n : Nat) (i : UInt16) (s : NES), PpuOk s → i.toNat + n ≤ 256 →
    PpuOk (oamDma.go n i s) ∧ ∃ l : List Kind, l.length = 2 * n ∧ (∀ k ∈ l, DmaKind a s.dmaPage k) ∧
      Chain l (tv s) (tv (oamDma.go n i s)) := by
  intro n
  induction n with
  | zero => intro i s h _; exact ⟨h, [], rfl, by simp, Chain.nil _⟩
  | succ n ih =>
    intro i s h hn
    rw [Keep.oamDma_go_succ]
    have c1 := readCycle_ok s ((s.dmaPage.toUInt16 <<< 8) ||| i) h
    have c2 := w2004_ok _ (readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1 c1.1
    have hi : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt16.toNat_add]; simp only [UInt16.toNat_one]; omega
    obtain ⟨o, l, hl, hk, hc⟩ := ih (i + 1) _ c2.1 (by omega)
    refine ⟨o, .read ((s.dmaPage.toUInt16 <<< 8) ||| i) :: .write 0x2004 _ :: l, by simp [hl]; omega, ?_,
      Chain.cons c1.2 (Chain.cons c2.2 hc)⟩
    have p1 := (cyc_keep (acc_read_page _) c1.2).2
    have p2 := (cyc_keep (fun v => by rw [acc_2004]) c2.2).2
    intro k hm
    simp only [List.mem_cons] at hm
    rcases hm with e | e | e
    · exact Or.inr (Or.inl ⟨i, UInt16.lt_iff_toNat_lt.mpr (by simp; omega), e⟩)
    · exact Or.inr (Or.inr ⟨_, e⟩)
    · have := hk k e
      simp only [tv] at p1 p2
      rw [p2, p1] at this
      exact this

theorem par (x : UInt64) : ((x + 1) &&& 1 != 0) = true ↔ x.toNat % 2 = 0 := by
  have e : x.toNat % 2 = (x % 2).toNat := by simp [UInt64.toNat_mod]
  rw [e]
  have : (x % 2).toNat = 0 ↔ x % 2 = 0 := by
    constructor
    · intro h; exact UInt64.toNat_inj.mp (by simpa using h)
    · intro h; rw [h]; rfl
  rw [this]
  simp only [bne_iff_ne, ne_eq]
  generalize x = y
  bv_decide

theorem readDmaOk_holds : Spec.ReadDmaOk := by
  intro s a h hd
  have e : rdS s a = readCycle (oamDma s a) a := by simp only [rdS, hd, ↓reduceIte]
  rw [e]
  have o0 : PpuOk { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } :=
    ok_pk h rfl id Or.inl
  have eo : oamDma s a = oamDma.go 256 0
      (if (readCycle { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } a).2.cyc &&& 1 != 0
       then (readCycle (readCycle { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } a).2 a).2
       else (readCycle { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } a).2) := rfl
  rw [eo]
  have c1 := readCycle_ok _ a o0
  generalize (readCycle { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } a).2 = s1 at c1 ⊢
  have q1 := cyc_keepS (acc_read_page a) c1.2
  have q1c : s1.cyc = s.cyc + 1 := q1.1
  have q1p : s1.dmaPage = s.dmaPage := q1.2
  by_cases hp : (s1.cyc &&& 1 != 0) = true
  · rw [if_pos hp]
    have hp' : s.cyc.toNat % 2 = 0 := by rw [q1c] at hp; exact (par s.cyc).mp hp
    have c2 := readCycle_ok _ a c1.1
    have q2p : (readCycle s1 a).2.dmaPage = s1.dmaPage := (cyc_keepS (acc_read_page a) c2.2).2
    obtain ⟨o3, l, hl, hk, hc⟩ := go_ok a 256 0 _ c2.1 (by decide)
    have c4 := readCycle_ok _ a o3
    refine ⟨c4.1, .read a :: .read a :: (l ++ [.read a]), ?_, ?_, ?_⟩
    · simp [hl, dmaLen, hp']
    · intro k hm
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hm
      rcases hm with e | e | e | e
      · exact Or.inl e
      · exact Or.inl e
      · have := hk k e; rw [q2p, q1p] at this; exact this
      · exact Or.inl e
    · exact Chain.cons c1.2 (Chain.cons c2.2 (chain_append hc (Chain.cons c4.2 (Chain.nil _))))
  · rw [if_neg hp]
    have hp' : ¬ s.cyc.toNat % 2 = 0 := by
      rw [q1c] at hp; intro x; exact hp ((par s.cyc).mpr x)
    obtain ⟨o3, l, hl, hk, hc⟩ := go_ok a 256 0 _ c1.1 (by decide)
    have c4 := readCycle_ok _ a o3
    refine ⟨c4.1, .read a :: (l ++ [.read a]), ?_, ?_, ?_⟩
    · simp [hl, dmaLen, hp']
    · intro k hm
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hm
      rcases hm with e | e | e
      · exact Or.inl e
      · have := hk k e; rw [q1p] at this; exact this
      · exact Or.inl e
    · exact Chain.cons c1.2 (chain_append hc (Chain.cons c4.2 (Chain.nil _)))

end Smb.Hardware.Ppu
