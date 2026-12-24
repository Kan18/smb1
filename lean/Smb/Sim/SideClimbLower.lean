import Smb.Routine.BonusSideBG

/-! Old Routine/BonusSideBG.lowerScan and stepLower, strengthened at the
lower hit to retain $04 for HandleClimbing. Reuse the original prologue,
loop and upper scan. The address comes from the actual stopping probe. -/
namespace Smb.Sim.SideClimb
open Smb Smb.Routine Smb.Symbolic Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin
open Smb.Routine.BonusSideBG
set_option linter.unusedVariables false
def LowerPost (R : UInt16 → UInt8) (sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.y = ram 0xEB + 1 ∧
  ((ram 0xCE < 8 ∨ 0xD0 ≤ ram 0xCE) → t.regs.pc = 0xDD9B ∧ t.ram 0 = ram 0) ∧
  ((8 ≤ ram 0xCE ∧ ram 0xCE < 0xD0) → bbTile prg R 0 (ram 0xEB + 1) ≠ 0 →
    t.regs.pc = 0xDD9C ∧ t.regs.a = bbTile prg R 0 (ram 0xEB + 1) ∧ t.ram 0 = ram 0 ∧
    t.ram 2 = bbRow prg R 0 (ram 0xEB + 1) ∧ t.ram 6 = bbLo prg R 0 (ram 0xEB + 1) ∧ t.ram 7 = 5 ∧ t.ram 4 = R 0x86 &&& 15) ∧
  ((8 ≤ ram 0xCE ∧ ram 0xCE < 0xD0) → bbTile prg R 0 (ram 0xEB + 1) = 0 →
    t.ram 0 = ram 0 - 1 ∧ (ram 0 - 1 ≠ 0 → t.regs.pc = 0xDD66) ∧ (ram 0 - 1 = 0 → t.regs.pc = 0xDD9B)) ∧
  (∀ i : UInt16, i ≠ 0 → (i < 2 || 7 < i) = true → i ≠ stackAt sp 0 → i ≠ stackAt sp 0xFF →
    i ≠ stackAt sp 0xFE → i ≠ stackAt sp 0xFD → i ≠ stackAt sp 0xFC → i ≠ stackAt sp 0xFB → t.ram i = ram i)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem lowerNibble (R : UInt16 → UInt8) (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDD85 ≤ a && a ≤ 0xDD9C || 0xE3B0 ≤ a && a ≤ 0xE431 ||
      0x9BDD ≤ a && a ≤ 0x9BF5) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (h1code : CodeAt prg 0x5D5E sideCheckCode)
    (hcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (hI : (p &&& 4 == 0) = false) (hy : ram 0xEB + 1 < 0x1C)
    (h86 : ram 0x86 = R 0x86) (hce : ram 0xCE = R 0xCE) (h6d : ram 0x6D = R 0x6D)
    (hbb : ∀ i : UInt16, 0x500 ≤ i → i < 0x800 → ram i = R i) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 100)).run ⟨⟨0xDD85, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ LowerPost R sp ram prg t := by
  have hbb' : ∀ i : UInt16, 1280 ≤ i → i < 2048 →
      (bif i == (256 ||| (sp + 255).toUInt16) &&& 2047 then 148
        else bif i == (256 ||| sp.toUInt16) &&& 2047 then 221 else ram i) = R i := by
    intro i h1 h2
    have e1 : (i == (256 ||| (sp + 255).toUInt16) &&& 2047) = false := by bv_decide
    have e2 : (i == (256 ||| sp.toUInt16) &&& 2047) = false := by bv_decide
    rw [e1, e2]; exact hbb i h1 h2
  have hprobe := sideProbe_call R
  revert hprobe; intro hprobe
  have hrts : prg 0x6431 = 0x60 := by
    have h := hcode; simp only [CodeAt, blockBufferCode, UInt16.reduceAdd] at h; simp [h]
  have h1 := h1code; simp only [CodeAt, sideCheckCode, UInt16.reduceAdd] at h1
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 100)).run ⟨⟨0xDD85, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [h1, hrts, hI, probeRam, stackAt] until [56731, 56732, 56678] calls [hprobe]
  all_goals
    intros
    clear h1 hrts h1code hcode hgcode hprobe hbb'
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [LowerPost, stackAt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i h0 hi s0 s1 s2 s3 s4 s5 => ?_⟩
    all_goals
      (try simp only [probeRam, bbTile, bbAddr, bbRow, bbLo, bbColumn, bbXSum, bbNybble, bbXAdd, bbYAdd, bbXPos,
        bbYPos, bbPage] at *)
      (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
theorem stepNibble (stop : UInt16) (hst : ∀ a : UInt16, scanPcs a = true → a ≠ stop) (sp : UInt8)
    (R prg : UInt16 → UInt8) (h1code : CodeAt prg 0x5D5E sideCheckCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (y c : UInt8) (hy : y + 1 < 0x1C) : ∀ t, BHp sp R prg y c t →
    Reach stop 100 t (fun u => (Frame sp prg u ∧ SK sp R u ∧ u.regs.pc = 0xDD9B ∧ (R 0xCE < 8 ∨ 0xD0 ≤ R 0xCE)) ∨
      (HitAt sp R prg (y + 1) c u ∧ u.ram 4 = R 0x86 &&& 15 ∧ 8 ≤ R 0xCE ∧ R 0xCE < 0xD0 ∧ bbTile prg R 0 (y + 1) ≠ 0) ∨
      (8 ≤ R 0xCE ∧ R 0xCE < 0xD0 ∧ bbTile prg R 0 (y + 1) = 0 ∧ (c - 1 ≠ 0 → Lp sp R prg (y + 1) (c - 1) u) ∧
        (c - 1 = 0 → Frame sp prg u ∧ SK sp R u ∧ u.regs.pc = 0xDD9B))) := by
  rintro ⟨⟨pc, a, x, y', s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, heb', h0, hk⟩ m
  dsimp only at hb hpr hs hI hpc heb' h0 hk ⊢
  subst hb hpc
  subst prg' s
  obtain ⟨h86, hce, h6d, hbb⟩ := sk_agree hk
  dsimp only at h86 hce h6d hbb
  obtain ⟨j, u, e, hb, hpr, hs, hI', hyu, hx, hhit, hzero, hfr⟩ := lowerNibble R stop
    (fun a h => hst a (by revert h; unfold scanPcs; bv_decide)) m a x y' sp p ram prg cyc h1code hbcode hgcode hI
    (by rw [heb']; exact hy) h86 hce h6d hbb
  rw [heb'] at hyu hhit hzero
  rw [hce, h0] at hx hhit hzero
  have hk' : SK sp R u := fun i hi => by
    simp only [sideScratch, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hi
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0', h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩, s0⟩, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩ := hi
    rw [hfr i h0' (by revert h2 h3 h4 h5 h6 h7; bv_decide) s0 s1 s2 s3 s4 s5]
    exact hk i (by simp [sideScratch, *])
  refine ⟨j, u, e, ?_⟩
  by_cases c1 : R 0xCE < 8 ∨ 0xD0 ≤ R 0xCE
  · exact Or.inl ⟨⟨hb, hpr, hs, hI'⟩, hk', (hx c1).1, c1⟩
  · have c1' : 8 ≤ R 0xCE ∧ R 0xCE < 0xD0 := by
      constructor <;> (revert c1; simp only [not_or]; intro ⟨a1, a2⟩; revert a1 a2; bv_decide)
    by_cases ct : bbTile prg R 0 (y + 1) = 0
    · obtain ⟨hz0, hn, hz⟩ := hzero c1' ct
      refine Or.inr (Or.inr ⟨c1'.1, c1'.2, ct, fun hc => ⟨⟨hb, hpr, hs, hI'⟩, hn hc, hyu, hz0, hk'⟩,
        fun hc => ⟨⟨hb, hpr, hs, hI'⟩, hk', hz hc⟩⟩)
    · obtain ⟨hpc, ha, hz0, c2, c6, c7, nib⟩ := hhit c1' ct
      exact Or.inr (Or.inl ⟨⟨⟨hb, hpr, hs, hI'⟩, hk', hpc, ha, hz0, c2, c6, c7⟩, nib, c1'.1, c1'.2, ct⟩)


end Smb.Sim.SideClimb
