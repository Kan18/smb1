import Smb.Hardware.NesKeep
import Std.Tactic.BVDecide

/-!
# Bus cycles keep RAM, ROM, `ctrl` and the DMA page; RAM and ROM reads return the arrays

The facts `Smb.Hardware.Tape` needs about `NES.rdS`, `NES.wrS` and `NES.tickS`, with no
assumption about PPU state, pending NMIs or the `unmodelled` flag.
-/
namespace Smb.Hardware.Keep
open Smb NES
set_option maxRecDepth 20000

/-! ## Bus cycles -/

/-- The access part of `NES.readCycle`, after its first dot. -/
def rmid (s : NES) (a : UInt16) : UInt8 × NES :=
    if a < 0x2000 then (s.ram.get! (a &&& 0x7FF).toNat, s)
    else if a < 0x4000 then NES.ppuRegRead s a
    else if a == 0x4016 || a == 0x4017 then
      let port : UInt8 := if a == 0x4016 then 1 else 2
      let pad := if port == 1 then s.pad0 else s.pad1
      let sh := if port == 1 then s.sh0 else s.sh1
      let bit := if s.strobe then pad &&& 1 else if s.padRead == port then s.padBit else sh &&& 1
      let shift := !s.strobe && s.padRead != port
      (s.bus &&& 0xE0 ||| bit, { s with
        padBit := bit, sh0 := if shift && port == 1 then (sh >>> 1) ||| 0x80 else s.sh0,
        sh1 := if shift && port == 2 then (sh >>> 1) ||| 0x80 else s.sh1 })
    else if a ≥ 0x8000 then (s.prgAt a, s)
    else (s.bus, { s with unmodelled := s.unmodelled || a == 0x4015 })

/-- The rest of `NES.readCycle`. -/
def rfin (a : UInt16) (p : UInt8 × NES) : UInt8 × NES :=
  let r := p.1
  let s := NES.endCycle { p.2 with bus := r, padRead := if a == 0x4016 then 1 else if a == 0x4017 then 2 else 0 }
  if a ≥ 0x2000 && a < 0x4000 && a &&& 7 == 2 then
    let r := (r &&& 0x9F) ||| (if s.spr0 then 0x40 else 0) ||| (if s.ovf then 0x20 else 0)
    (r, { s with bus := r, iolatch := r })
  else (r, s)

theorem readCycle_eq (s : NES) (a : UInt16) : NES.readCycle s a = rfin a (rmid (NES.beginCycle s) a) := rfl

theorem rmid_state (s : NES) (a : UInt16) : kp (rmid s a).2 = kp s ∧ (rmid s a).2.dead = s.dead := by
  unfold rmid
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ppuRegRead s a
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem rfin_state (a : UInt16) (p : UInt8 × NES) : kp (rfin a p).2 = kp p.2 ∧ DK p.2 (rfin a p).2 := by
  have e := endCycle { p.2 with bus := p.1, padRead := if a == 0x4016 then 1 else if a == 0x4017 then 2 else 0 }
  unfold rfin
  dsimp only
  split
  · exact ⟨e.1, e.2⟩
  · exact ⟨e.1, e.2⟩

theorem readCycle_state (s : NES) (a : UInt16) :
    kp (NES.readCycle s a).2 = kp s ∧ DK s (NES.readCycle s a).2 := by
  rw [readCycle_eq]
  have b := beginCycle s
  have m := rmid_state (NES.beginCycle s) a
  have f := rfin_state a (rmid (NES.beginCycle s) a)
  exact ⟨f.1.trans (m.1.trans b.1), fun h => f.2 (by rw [m.2]; exact b.2 h)⟩

theorem rfin_val (a : UInt16) (p : UInt8 × NES) (ha : ¬ (0x2000 ≤ a ∧ a < 0x4000)) : (rfin a p).1 = p.1 := by
  unfold rfin
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact absurd ⟨h.1.1, h.1.2⟩ ha
  · rfl

theorem readCycle_ram (s : NES) (a : UInt16) (ha : a < 0x2000) :
    (NES.readCycle s a).1 = s.ram.get! (a &&& 0x7FF).toNat := by
  rw [readCycle_eq, rfin_val _ _ (by intro h; exact absurd ha (by bv_decide))]
  unfold rmid
  simp only [ha, ↓reduceIte]
  rw [(kp_f (beginCycle s).1).1]

theorem readCycle_rom (s : NES) (a : UInt16) (ha : 0x8000 ≤ a) :
    (NES.readCycle s a).1 = s.prg.get! (a &&& 0x7FFF).toNat := by
  rw [readCycle_eq, rfin_val _ _ (by intro h; exact absurd h.2 (by bv_decide))]
  have h1 : ¬ (a < 0x2000) := by bv_decide
  have h2 : ¬ (a < 0x4000) := by bv_decide
  have h3 : (a == 0x4016 || a == 0x4017) = false := by
    have : a ≠ 0x4016 := by bv_decide
    have : a ≠ 0x4017 := by bv_decide
    simp_all
  unfold rmid
  simp only [h1, h2, h3, ha, ↓reduceIte, Bool.false_eq_true]
  simp only [prgAt]
  rw [(kp_f (beginCycle s).1).2.1]

theorem oamDma_go_succ (n : Nat) (i : UInt16) (s : NES) : oamDma.go (n + 1) i s =
    oamDma.go n (i + 1) (NES.endCycle { NES.ppuRegWrite (NES.beginCycle (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).2) 0x2004
      (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1 with
      bus := (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1, padRead := 0 }) := rfl

theorem oamDma_go (n : Nat) (i : UInt16) (s : NES) :
    kp (oamDma.go n i s) = kp s ∧ DK s (oamDma.go n i s) := by
  induction n generalizing i s with
  | zero => exact ⟨rfl, id⟩
  | succ n ih =>
    rw [oamDma_go_succ]
    have r := readCycle_state s ((s.dmaPage.toUInt16 <<< 8) ||| i)
    have b := beginCycle (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).2
    have bf := kp_f b.1
    have rf := kp_f r.1
    have w1 := ppuRegWrite_ram (NES.beginCycle (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).2) 0x2004
      (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1
    have w2 := ppuRegWrite_prg (NES.beginCycle (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).2) 0x2004
      (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1
    have w4 := ppuRegWrite_dmaPending (NES.beginCycle (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).2) 0x2004
      (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1
    have w5 := ppuRegWrite_dmaPage (NES.beginCycle (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).2) 0x2004
      (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1
    have w6 := ppuRegWrite_dead (NES.beginCycle (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).2) 0x2004
      (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1
    have w3 : (NES.ppuRegWrite (NES.beginCycle (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).2) 0x2004
      (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1).ctrl =
        (NES.beginCycle (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).2).ctrl := by
      exact ppuRegWrite_ctrl_ne _ _ _ (by decide)
    have e := endCycle { NES.ppuRegWrite (NES.beginCycle (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).2) 0x2004
      (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1 with
      bus := (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1, padRead := 0 }
    have g := ih (i + 1) (NES.endCycle { NES.ppuRegWrite (NES.beginCycle (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).2) 0x2004
      (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1 with
      bus := (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1, padRead := 0 })
    refine ⟨g.1.trans (e.1.trans ?_), fun h => g.2 (e.2 ?_)⟩
    · simp only [kp, Prod.mk.injEq]
      have w0 := ppuRegWrite_regs (NES.beginCycle (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).2) 0x2004
        (NES.readCycle s ((s.dmaPage.toUInt16 <<< 8) ||| i)).1
      exact ⟨w0.trans ((kp_regs b.1).trans (kp_regs r.1)), w1.trans (bf.1.trans rf.1), w2.trans (bf.2.1.trans rf.2.1), w3.trans (bf.2.2.1.trans rf.2.2.1),
        w4.trans (bf.2.2.2.1.trans rf.2.2.2.1), w5.trans (bf.2.2.2.2.trans rf.2.2.2.2)⟩
    · show (NES.ppuRegWrite _ _ _).dead = 0
      rw [w6]; exact b.2 (r.2 h)

/-- A read: RAM, ROM, `ctrl` and the DMA page are kept, a pending DMA is consumed, and the value
of a RAM or ROM read is the array's. -/
theorem rdS_f (s : NES) (a : UInt16) :
    (NES.rdS s a).2.ram = s.ram ∧ (NES.rdS s a).2.prg = s.prg ∧ (NES.rdS s a).2.ctrl = s.ctrl ∧
    (NES.rdS s a).2.dmaPage = s.dmaPage ∧ (NES.rdS s a).2.dmaPending = false ∧ DK s (NES.rdS s a).2 ∧
    (a < 0x2000 → (NES.rdS s a).1 = s.ram.get! (a &&& 0x7FF).toNat) ∧
    (0x8000 ≤ a → (NES.rdS s a).1 = s.prg.get! (a &&& 0x7FFF).toNat) := by
  unfold NES.rdS
  split
  · rename_i hp
    -- the DMA runs first
    have hd : kp (oamDma s a) = kp { s with dmaPending := false } ∧ DK s (oamDma s a) := by
      unfold oamDma; dsimp only
      have r1 := readCycle_state { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } a
      split
      · have r2 := readCycle_state (NES.readCycle { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } a).2 a
        have g := oamDma_go 256 0 (NES.readCycle (NES.readCycle { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } a).2 a).2
        exact ⟨g.1.trans (r2.1.trans r1.1), fun h => g.2 (r2.2 (r1.2 h))⟩
      · have g := oamDma_go 256 0 (NES.readCycle { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } a).2
        exact ⟨g.1.trans r1.1, fun h => g.2 (r1.2 h)⟩
    have r := readCycle_state (oamDma s a) a
    have f := kp_f (r.1.trans hd.1)
    refine ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.2, f.2.2.2.1, fun h => r.2 (hd.2 h), fun ha => ?_, fun ha => ?_⟩
    · rw [readCycle_ram _ _ ha, (kp_f hd.1).1]
    · rw [readCycle_rom _ _ ha, (kp_f hd.1).2.1]
  · rename_i hp
    have r := readCycle_state s a
    have f := kp_f r.1
    refine ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.2, by rw [f.2.2.2.1]; simpa using hp, r.2,
      fun ha => readCycle_ram _ _ ha, fun ha => readCycle_rom _ _ ha⟩

/-- The access part of `NES.wrS`, after its first dot. -/
def wmid (s : NES) (a : UInt16) (b : UInt8) : NES :=
    if a < 0x2000 then s.setRam (a &&& 0x7FF).toNat b
    else if a < 0x4000 then NES.ppuRegWrite s a b
    else if a == 0x4014 then { s with dmaPending := true, dmaPage := b }
    else if a == 0x4016 then
      let on := b &&& 1 != 0
      { s with strobe := on, polls := s.polls + (if s.strobe && !on then 1 else 0) }
    else if a == 0x4015 && b &&& 0x10 != 0 then { s with unmodelled := true }
    else s

theorem wrS_eq (s : NES) (a : UInt16) (b : UInt8) :
    NES.wrS s a b = NES.endCycle (wmid { NES.beginCycle s with bus := b, padRead := 0 } a b) := rfl

theorem wmid_f (s : NES) (a : UInt16) (b : UInt8) (hd : s.dead = 0) :
    (wmid s a b).ram = (if a < 0x2000 then s.ram.set! (a &&& 0x7FF).toNat b else s.ram) ∧
    (wmid s a b).prg = s.prg ∧
    (wmid s a b).ctrl = (if 0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 0 then b else s.ctrl) ∧
    (wmid s a b).dmaPending = (if a = 0x4014 then true else s.dmaPending) ∧
    (wmid s a b).dmaPage = (if a = 0x4014 then b else s.dmaPage) ∧
    (wmid s a b).dead = 0 := by
  unfold wmid
  by_cases h1 : a < 0x2000
  · have n1 : ¬ (0x2000 ≤ a) := by bv_decide
    have n2 : a ≠ 0x4014 := by bv_decide
    simp only [h1, ↓reduceIte, n1, false_and, n2, setRam]
    first | exact ⟨rfl, rfl, rfl, rfl, rfl, hd⟩ | simp [hd]
  · by_cases h2 : a < 0x4000
    · have n1 : 0x2000 ≤ a := by bv_decide
      have n2 : a ≠ 0x4014 := by bv_decide
      simp only [h1, h2, ↓reduceIte, n1, true_and, n2]
      refine ⟨ppuRegWrite_ram _ _ _, ppuRegWrite_prg _ _ _, ?_, ppuRegWrite_dmaPending _ _ _,
        ppuRegWrite_dmaPage _ _ _, by rw [ppuRegWrite_dead]; exact hd⟩
      rw [ppuRegWrite_ctrl _ _ _ hd]
    · have n2 : ¬ (0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 0) := fun h => h2 h.2.1
      simp only [h1, h2, ↓reduceIte, n2]
      by_cases h3 : a = 0x4014
      · subst h3; simp only [beq_self_eq_true, ↓reduceIte]; first | exact ⟨rfl, rfl, rfl, rfl, rfl, hd⟩ | simp [hd]
      · have h3' : (a == 0x4014) = false := by simpa using h3
        simp only [h3', h3, Bool.false_eq_true, ↓reduceIte]
        split
        · first | exact ⟨rfl, rfl, rfl, rfl, rfl, hd⟩ | simp [hd]
        split
        · first | exact ⟨rfl, rfl, rfl, rfl, rfl, hd⟩ | simp [hd]
        · first | exact ⟨rfl, rfl, rfl, rfl, rfl, hd⟩ | simp [hd]

/-- A write, once the PPU is past its first pre-render line. -/
theorem wrS_f (s : NES) (a : UInt16) (b : UInt8) (hd : s.dead = 0) :
    (NES.wrS s a b).ram = (if a < 0x2000 then s.ram.set! (a &&& 0x7FF).toNat b else s.ram) ∧
    (NES.wrS s a b).prg = s.prg ∧
    (NES.wrS s a b).ctrl = (if 0x2000 ≤ a ∧ a < 0x4000 ∧ a &&& 7 = 0 then b else s.ctrl) ∧
    (NES.wrS s a b).dmaPending = (if a = 0x4014 then true else s.dmaPending) ∧
    (NES.wrS s a b).dmaPage = (if a = 0x4014 then b else s.dmaPage) ∧
    (NES.wrS s a b).dead = 0 := by
  rw [wrS_eq]
  have bc := beginCycle s
  have bf := kp_f bc.1
  have m := wmid_f { NES.beginCycle s with bus := b, padRead := 0 } a b (bc.2 hd)
  have e := endCycle (wmid { NES.beginCycle s with bus := b, padRead := 0 } a b)
  have ef := kp_f e.1
  refine ⟨?_, ?_, ?_, ?_, ?_, e.2 m.2.2.2.2.2⟩
  · rw [ef.1, m.1]; dsimp only; rw [bf.1]
  · rw [ef.2.1, m.2.1]; exact bf.2.1
  · rw [ef.2.2.1, m.2.2.1]; dsimp only; rw [bf.2.2.1]
  · rw [ef.2.2.2.1, m.2.2.2.1]; dsimp only; rw [bf.2.2.2.1]
  · rw [ef.2.2.2.2, m.2.2.2.2.1]; dsimp only; rw [bf.2.2.2.2]

theorem tickS_f (s : NES) : kp (NES.tickS s) = kp s ∧ DK s (NES.tickS s) := tickS s

theorem rdS_regs (s : NES) (a : UInt16) : Bus.regs (NES.rdS s a).2 = Bus.regs s := by
  unfold NES.rdS
  split
  · have r := readCycle_state (oamDma s a) a
    have hd : kp (oamDma s a) = kp { s with dmaPending := false } := by
      unfold oamDma; dsimp only
      have r1 := readCycle_state { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } a
      split
      · have r2 := readCycle_state (NES.readCycle { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } a).2 a
        have g := oamDma_go 256 0 (NES.readCycle (NES.readCycle { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } a).2 a).2
        exact g.1.trans (r2.1.trans r1.1)
      · have g := oamDma_go 256 0 (NES.readCycle { s with dmaPending := false, unmodelled := s.unmodelled || rendering s } a).2
        exact g.1.trans r1.1
    exact (kp_regs (r.1.trans hd)).trans rfl
  · exact kp_regs (readCycle_state s a).1

theorem wmid_regs (s : NES) (a : UInt16) (b : UInt8) : Bus.regs (wmid s a b) = Bus.regs s := by
  unfold wmid
  split
  · rfl
  split
  · exact ppuRegWrite_regs _ _ _
  repeat' split
  all_goals rfl

theorem wrS_regs (s : NES) (a : UInt16) (b : UInt8) : Bus.regs (NES.wrS s a b) = Bus.regs s := by
  rw [wrS_eq]
  rw [kp_regs (endCycle _).1, wmid_regs]
  exact kp_regs (beginCycle s).1

end Smb.Hardware.Keep
