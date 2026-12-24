import Smb.Hardware.FixRun
import Smb.Hardware.FixTV

namespace Smb.Hardware.FixHyp
open Smb Ppu BodyRun FixRun

/-- The fixed code's bytes in the game's ROM. -/
theorem rom_bytes :
    [prg.get! 0x82, prg.get! 0x83, prg.get! 0x84, prg.get! 0x85, prg.get! 0x86, prg.get! 0x87,
     prg.get! 0x88, prg.get! 0x89, prg.get! 0x8A, prg.get! 0x8B, prg.get! 0x8C, prg.get! 0x8D,
     prg.get! 0x8E, prg.get! 0x178, prg.get! 0x179, prg.get! 0x17A, prg.get! 0x17B, prg.get! 0x17C,
     prg.get! 0x17D, prg.get! 0x17E, prg.get! 0x17F, prg.get! 0x180, prg.get! 0x181, prg.get! 0x57,
     prg.get! 0x58, prg.get! 0x59, prg.get! 0x7FFA, prg.get! 0x7FFB] =
    [0xAD, 0x78, 0x07, 0x29, 0x7F, 0x8D, 0x78, 0x07, 0x29, 0x7E, 0x8D, 0x00, 0x20,
     0xAD, 0x02, 0x20, 0x68, 0x09, 0x80, 0x8D, 0x00, 0x20, 0x40, 0x4C, 0x57, 0x80, 0x82, 0x80] := by
  native_decide

theorem prg_82 : prg.get! ((32898 : UInt16) &&& 32767).toNat = 173 := by native_decide
theorem prg_83 : prg.get! ((32899 : UInt16) &&& 32767).toNat = 120 := by native_decide
theorem prg_84 : prg.get! ((32900 : UInt16) &&& 32767).toNat = 7 := by native_decide
theorem prg_85 : prg.get! ((32901 : UInt16) &&& 32767).toNat = 41 := by native_decide
theorem prg_86 : prg.get! ((32902 : UInt16) &&& 32767).toNat = 127 := by native_decide
theorem prg_87 : prg.get! ((32903 : UInt16) &&& 32767).toNat = 141 := by native_decide
theorem prg_88 : prg.get! ((32904 : UInt16) &&& 32767).toNat = 120 := by native_decide
theorem prg_89 : prg.get! ((32905 : UInt16) &&& 32767).toNat = 7 := by native_decide
theorem prg_8a : prg.get! ((32906 : UInt16) &&& 32767).toNat = 41 := by native_decide
theorem prg_8b : prg.get! ((32907 : UInt16) &&& 32767).toNat = 126 := by native_decide
theorem prg_8c : prg.get! ((32908 : UInt16) &&& 32767).toNat = 141 := by native_decide
theorem prg_8d : prg.get! ((32909 : UInt16) &&& 32767).toNat = 0 := by native_decide
theorem prg_8e : prg.get! ((32910 : UInt16) &&& 32767).toNat = 32 := by native_decide
theorem prg_178 : prg.get! ((33144 : UInt16) &&& 32767).toNat = 173 := by native_decide
theorem prg_179 : prg.get! ((33145 : UInt16) &&& 32767).toNat = 2 := by native_decide
theorem prg_17a : prg.get! ((33146 : UInt16) &&& 32767).toNat = 32 := by native_decide
theorem prg_17b : prg.get! ((33147 : UInt16) &&& 32767).toNat = 104 := by native_decide
theorem prg_17c : prg.get! ((33148 : UInt16) &&& 32767).toNat = 9 := by native_decide
theorem prg_17d : prg.get! ((33149 : UInt16) &&& 32767).toNat = 128 := by native_decide
theorem prg_17e : prg.get! ((33150 : UInt16) &&& 32767).toNat = 141 := by native_decide
theorem prg_17f : prg.get! ((33151 : UInt16) &&& 32767).toNat = 0 := by native_decide
theorem prg_180 : prg.get! ((33152 : UInt16) &&& 32767).toNat = 32 := by native_decide
theorem prg_181 : prg.get! ((33153 : UInt16) &&& 32767).toNat = 64 := by native_decide
theorem prg_57 : prg.get! ((32855 : UInt16) &&& 32767).toNat = 76 := by native_decide
theorem prg_58 : prg.get! ((32856 : UInt16) &&& 32767).toNat = 87 := by native_decide
theorem prg_59 : prg.get! ((32857 : UInt16) &&& 32767).toNat = 128 := by native_decide
theorem prg_7ffa : prg.get! ((65530 : UInt16) &&& 32767).toNat = 130 := by native_decide
theorem prg_7ffb : prg.get! ((65531 : UInt16) &&& 32767).toNat = 128 := by native_decide
theorem w_7807 : ((120 : UInt8).toUInt16 ||| ((7 : UInt8).toUInt16 <<< 8)) = 1912 := by decide
theorem w_0020 : ((0 : UInt8).toUInt16 ||| ((32 : UInt8).toUInt16 <<< 8)) = 8192 := by decide
theorem w_0220 : ((2 : UInt8).toUInt16 ||| ((32 : UInt8).toUInt16 <<< 8)) = 8194 := by decide
theorem w_5780 : ((87 : UInt8).toUInt16 ||| ((128 : UInt8).toUInt16 <<< 8)) = 32855 := by decide
theorem w_8280 : ((130 : UInt8).toUInt16 ||| ((128 : UInt8).toUInt16 <<< 8)) = 32898 := by decide

syntax "fix_norm" : tactic
macro_rules
  | `(tactic| fix_norm) => `(tactic|
      simp (config := {decide := true}) only [CPU.fetch, CPU.fetch16, CPU.aAbs, CPU.ld, CPU.st,
        CPU.setA, CPU.setNZ, CPU.dummyPc, CPU.dummyStack, CPU.pull, CPU.push, CPU.aluOperand, CPU.isAlu,
        CPU.alu, CPU.interrupt, CPU.nmi, bind_assoc, pure_bind, ite_bind, List.nil_append, List.cons_append, List.append_assoc,
        UInt16.reduceAdd, w_7807, w_0020, w_0220, w_5780, w_8280,
            prg_82, prg_83, prg_84, prg_85, prg_86, prg_87, prg_88, prg_89, prg_8a, prg_8b, prg_8c, prg_8d, prg_8e, prg_178, prg_179, prg_17a, prg_17b, prg_17c, prg_17d, prg_17e, prg_17f, prg_180, prg_181, prg_57, prg_58, prg_59, prg_7ffa, prg_7ffb, ↓reduceIte, ite_true, ite_false, ite_self])

syntax "fix_tac" : tactic
macro_rules
  | `(tactic| fix_tac) => `(tactic| (
      repeat' (first
        | fix_norm
        | with_reducible apply FixRun.getRegs
        | with_reducible apply Run.bind (FixRun.modRegs _)
        | with_reducible apply FixRun.rdR _ (by first | decide | (dsimp only; decide))
        | with_reducible apply FixRun.rd
        | with_reducible apply Run.bind (FixRun.wr _ _ (by first | decide | (dsimp only; decide) | bv_decide (config := { enums := false })))
        | with_reducible apply FixRun.tail
        | with_reducible apply Run.bind FixRun.clear
        | with_reducible apply FixRun.ex
        | with_reducible apply FixRun.pre_fact
        | with_reducible apply FixRun.pending
        | intro _
        | (split <;> try (exfalso; simp (config := {decide := true}) at *; done))
        | dsimp only
        | simp (config := {decide := true}) only [CPU.exec])))

variable {v0 : TV} {h : Bool}

syntax "fix_r" : tactic
macro_rules
  | `(tactic| fix_r) => `(tactic| first | trivial | rfl | (dsimp only; bv_decide (config := { enums := false })) | (refine ⟨rfl, ?_⟩; dsimp only; bv_decide (config := { enums := false })) | (refine ⟨rfl, ?_⟩; bv_decide (config := { enums := false })))

syntax "fix_close" : tactic
macro_rules
  | `(tactic| fix_close) => `(tactic| all_goals first
      | (refine FixRun.mono FixRun.unsupported (fun _ x => x) (fun o ho => ⟨_, ?_, ho⟩); fix_r)
      | (refine ⟨fun o ho => ⟨_, ?_, ho⟩⟩; fix_r))

theorem run_8082 (ks0 : List Kind) (a x y s p : UInt8) :
    Run (TapeSim.stepQ (σ := Obs)) (Tr v0 ks0 ⟨32898, a, x, y, s, p⟩ h)
      (fun o => ∃ r : Regs, (r.pc = 0x8085) ∧ Tr v0 (ks0 ++ [.read 32898, .read 32899, .read 32900, .read 1912]) r h o) := by
  unfold TapeSim.stepQ
  fix_tac
  fix_close

theorem run_8085 (ks0 : List Kind) (a x y s p : UInt8) :
    Run (TapeSim.stepQ (σ := Obs)) (Tr v0 ks0 ⟨32901, a, x, y, s, p⟩ h)
      (fun o => ∃ r : Regs, (r.pc = 0x8087) ∧ Tr v0 (ks0 ++ [.read 32901, .read 32902]) r h o) := by
  unfold TapeSim.stepQ
  fix_tac
  fix_close

theorem run_8087 (ks0 : List Kind) (a x y s p : UInt8) :
    Run (TapeSim.stepQ (σ := Obs)) (Tr v0 ks0 ⟨32903, a, x, y, s, p⟩ h)
      (fun o => ∃ r : Regs, (r.pc = 0x808A) ∧ Tr v0 (ks0 ++ [.read 32903, .read 32904, .read 32905, .write 1912 a]) r h o) := by
  unfold TapeSim.stepQ
  fix_tac
  fix_close

theorem run_808a (ks0 : List Kind) (a x y s p : UInt8) :
    Run (TapeSim.stepQ (σ := Obs)) (Tr v0 ks0 ⟨32906, a, x, y, s, p⟩ h)
      (fun o => ∃ r : Regs, (r.pc = 0x808C ∧ r.a &&& 0x80 = 0) ∧ Tr v0 (ks0 ++ [.read 32906, .read 32907]) r h o) := by
  unfold TapeSim.stepQ
  fix_tac
  fix_close

theorem run_808c (ks0 : List Kind) (a x y s p : UInt8) :
    Run (TapeSim.stepQ (σ := Obs)) (Tr v0 ks0 ⟨32908, a, x, y, s, p⟩ h)
      (fun o => ∃ r : Regs, (True) ∧ Tr v0 (ks0 ++ [.read 32908, .read 32909, .read 32910, .write 8192 a]) r h o) := by
  unfold TapeSim.stepQ
  fix_tac
  fix_close

theorem run_817b (ks0 : List Kind) (a x y s p : UInt8) :
    Run (TapeSim.stepQ (σ := Obs)) (Tr v0 ks0 ⟨33147, a, x, y, s, p⟩ h)
      (fun o => ∃ r : Regs, (r.pc = 0x817C) ∧ Tr v0 (ks0 ++ [.read 33147, .read 33148, .read (256 ||| s.toUInt16), .read (256 ||| (s + 1).toUInt16)]) r h o) := by
  unfold TapeSim.stepQ
  fix_tac
  fix_close

theorem run_817c (ks0 : List Kind) (a x y s p : UInt8) :
    Run (TapeSim.stepQ (σ := Obs)) (Tr v0 ks0 ⟨33148, a, x, y, s, p⟩ h)
      (fun o => ∃ r : Regs, (r.pc = 0x817E ∧ r.a &&& 0x80 ≠ 0) ∧ Tr v0 (ks0 ++ [.read 33148, .read 33149]) r h o) := by
  unfold TapeSim.stepQ
  fix_tac
  fix_close

theorem run_817e (ks0 : List Kind) (a x y s p : UInt8) :
    Run (TapeSim.stepQ (σ := Obs)) (Tr v0 ks0 ⟨33150, a, x, y, s, p⟩ h)
      (fun o => ∃ r : Regs, (r.pc = 0x8181) ∧ Tr v0 (ks0 ++ [.read 33150, .read 33151, .read 33152, .write 8192 a]) r h o) := by
  unfold TapeSim.stepQ
  fix_tac
  fix_close

theorem run_8181 (ks0 : List Kind) (a x y s p : UInt8) :
    Run (TapeSim.stepQ (σ := Obs)) (Tr v0 ks0 ⟨33153, a, x, y, s, p⟩ h)
      (fun o => ∃ r : Regs, (True) ∧ Tr v0 (ks0 ++ [.read 33153, .read 33154, .read (256 ||| s.toUInt16), .read (256 ||| (s + 1).toUInt16), .read (256 ||| (s + 1 + 1).toUInt16), .read (256 ||| (s + 1 + 1 + 1).toUInt16)]) r h o) := by
  unfold TapeSim.stepQ
  fix_tac
  fix_close

theorem run_8057 (ks0 : List Kind) (a x y s p : UInt8) :
    Run (TapeSim.stepQ (σ := Obs)) (Tr v0 ks0 ⟨32855, a, x, y, s, p⟩ h)
      (fun o => ∃ r : Regs, (r.pc = 0x8057) ∧ Tr v0 (ks0 ++ [.read 32855, .read 32856, .read 32857]) r h o) := by
  unfold TapeSim.stepQ
  fix_tac
  fix_close

theorem run_nmi (ks0 : List Kind) (a x y s p : UInt8) :
    Run (CPU.nmi (σ := Obs)) (Tr v0 ks0 ⟨0x8057, a, x, y, s, p⟩ h)
      (fun o => ∃ (v1 : TV) (h' : Bool) (r : Regs) (b1 b2 b3 : UInt8),
        Chain (ks0 ++ [.read 32855, .read 32855, .write (256 ||| s.toUInt16) b1,
          .write (256 ||| (s - 1).toUInt16) b2]) v0 v1 ∧ r.pc = 0x8082 ∧
        Tr { v1 with nmiPending := false } [.write (256 ||| (s - 1 - 1).toUInt16) b3, .read 65530, .read 65531]
          r h' o) := by
  fix_tac
  exact FixRun.mono (FixRun.modRegs _) (fun _ x => x)
    (fun o ho => ⟨_, _, _, _, _, _, by assumption, rfl, ho⟩)

theorem run_8178 {v : TV} (a x y s p : UInt8) :
    Run (TapeSim.stepQ (σ := Obs)) (TrD v ⟨0x8178, a, x, y, s, p⟩ h)
      (fun o => ∃ (v0 : TV) (l : List Kind) (r : Regs), (v0 = v ∨ v0 = { v with dmaPending := false }) ∧
        (∀ k ∈ l, DmaKind 0x8178 v.dmaPage k) ∧ l.length ≤ 515 ∧ r.pc = 0x817B ∧
        Tr v0 (l ++ [.read 33145, .read 33146, .read 8194]) r h o) := by
  unfold TapeSim.stepQ
  simp only [CPU.fetch, bind_assoc]
  apply FixRun.getRegsD
  apply Run.bind (FixRun.modRegsD _)
  intro _
  dsimp only
  apply FixRun.rdD _ (by decide)
  intro v0 l hv hl hn
  fix_tac
  all_goals first
    | exact FixRun.mono FixRun.unsupported (fun _ x => x) (fun o ho => ⟨v0, l, _, hv, hl, hn, rfl, ho⟩)
    | exact ⟨fun o ho => ⟨v0, l, _, hv, hl, hn, rfl, ho⟩⟩

end Smb.Hardware.FixHyp
