import Smb.Boot.WatchExec0
import Smb.Boot.WatchExec1
import Smb.Boot.WatchExec2
import Smb.Boot.WatchExec3
import Smb.Boot.Start

/-!
# `Watch` runs: the NES component is the plain run, and a fault implies `unmodelled`

* `step`: one `CPU.step`.
* `stepN`: `n` steps (`Smb.Boot.stepN` on the NES side).
* `frame`, `runFrames`: `Watch.frame` / `Watch.runFrames` against `NES.frame` / `NES.runFrames`.
* `cpuFault_of_unmodelled`: `(NES.runFrames inputs initial).unmodelled = false → cpuFault inputs = false`.
* `runFrames_clean`: and then `Watch.runFrames inputs ⟨initial, false⟩ = ⟨NES.runFrames inputs initial, false⟩`.
-/
namespace Smb.Boot.WatchSim
open Smb Smb.Plan Smb.Routine.PpuFrame

set_option maxRecDepth 20000

namespace WSim

theorem exec (op : UInt8) : WSim (CPU.exec (σ := NES) op) (CPU.exec (σ := Watch) op) := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := op
  match n, hn with
  | 0, _ => exact exec_00
  | 1, _ => exact exec_01
  | 2, _ => exact exec_02
  | 3, _ => exact exec_03
  | 4, _ => exact exec_04
  | 5, _ => exact exec_05
  | 6, _ => exact exec_06
  | 7, _ => exact exec_07
  | 8, _ => exact exec_08
  | 9, _ => exact exec_09
  | 10, _ => exact exec_0a
  | 11, _ => exact exec_0b
  | 12, _ => exact exec_0c
  | 13, _ => exact exec_0d
  | 14, _ => exact exec_0e
  | 15, _ => exact exec_0f
  | 16, _ => exact exec_10
  | 17, _ => exact exec_11
  | 18, _ => exact exec_12
  | 19, _ => exact exec_13
  | 20, _ => exact exec_14
  | 21, _ => exact exec_15
  | 22, _ => exact exec_16
  | 23, _ => exact exec_17
  | 24, _ => exact exec_18
  | 25, _ => exact exec_19
  | 26, _ => exact exec_1a
  | 27, _ => exact exec_1b
  | 28, _ => exact exec_1c
  | 29, _ => exact exec_1d
  | 30, _ => exact exec_1e
  | 31, _ => exact exec_1f
  | 32, _ => exact exec_20
  | 33, _ => exact exec_21
  | 34, _ => exact exec_22
  | 35, _ => exact exec_23
  | 36, _ => exact exec_24
  | 37, _ => exact exec_25
  | 38, _ => exact exec_26
  | 39, _ => exact exec_27
  | 40, _ => exact exec_28
  | 41, _ => exact exec_29
  | 42, _ => exact exec_2a
  | 43, _ => exact exec_2b
  | 44, _ => exact exec_2c
  | 45, _ => exact exec_2d
  | 46, _ => exact exec_2e
  | 47, _ => exact exec_2f
  | 48, _ => exact exec_30
  | 49, _ => exact exec_31
  | 50, _ => exact exec_32
  | 51, _ => exact exec_33
  | 52, _ => exact exec_34
  | 53, _ => exact exec_35
  | 54, _ => exact exec_36
  | 55, _ => exact exec_37
  | 56, _ => exact exec_38
  | 57, _ => exact exec_39
  | 58, _ => exact exec_3a
  | 59, _ => exact exec_3b
  | 60, _ => exact exec_3c
  | 61, _ => exact exec_3d
  | 62, _ => exact exec_3e
  | 63, _ => exact exec_3f
  | 64, _ => exact exec_40
  | 65, _ => exact exec_41
  | 66, _ => exact exec_42
  | 67, _ => exact exec_43
  | 68, _ => exact exec_44
  | 69, _ => exact exec_45
  | 70, _ => exact exec_46
  | 71, _ => exact exec_47
  | 72, _ => exact exec_48
  | 73, _ => exact exec_49
  | 74, _ => exact exec_4a
  | 75, _ => exact exec_4b
  | 76, _ => exact exec_4c
  | 77, _ => exact exec_4d
  | 78, _ => exact exec_4e
  | 79, _ => exact exec_4f
  | 80, _ => exact exec_50
  | 81, _ => exact exec_51
  | 82, _ => exact exec_52
  | 83, _ => exact exec_53
  | 84, _ => exact exec_54
  | 85, _ => exact exec_55
  | 86, _ => exact exec_56
  | 87, _ => exact exec_57
  | 88, _ => exact exec_58
  | 89, _ => exact exec_59
  | 90, _ => exact exec_5a
  | 91, _ => exact exec_5b
  | 92, _ => exact exec_5c
  | 93, _ => exact exec_5d
  | 94, _ => exact exec_5e
  | 95, _ => exact exec_5f
  | 96, _ => exact exec_60
  | 97, _ => exact exec_61
  | 98, _ => exact exec_62
  | 99, _ => exact exec_63
  | 100, _ => exact exec_64
  | 101, _ => exact exec_65
  | 102, _ => exact exec_66
  | 103, _ => exact exec_67
  | 104, _ => exact exec_68
  | 105, _ => exact exec_69
  | 106, _ => exact exec_6a
  | 107, _ => exact exec_6b
  | 108, _ => exact exec_6c
  | 109, _ => exact exec_6d
  | 110, _ => exact exec_6e
  | 111, _ => exact exec_6f
  | 112, _ => exact exec_70
  | 113, _ => exact exec_71
  | 114, _ => exact exec_72
  | 115, _ => exact exec_73
  | 116, _ => exact exec_74
  | 117, _ => exact exec_75
  | 118, _ => exact exec_76
  | 119, _ => exact exec_77
  | 120, _ => exact exec_78
  | 121, _ => exact exec_79
  | 122, _ => exact exec_7a
  | 123, _ => exact exec_7b
  | 124, _ => exact exec_7c
  | 125, _ => exact exec_7d
  | 126, _ => exact exec_7e
  | 127, _ => exact exec_7f
  | 128, _ => exact exec_80
  | 129, _ => exact exec_81
  | 130, _ => exact exec_82
  | 131, _ => exact exec_83
  | 132, _ => exact exec_84
  | 133, _ => exact exec_85
  | 134, _ => exact exec_86
  | 135, _ => exact exec_87
  | 136, _ => exact exec_88
  | 137, _ => exact exec_89
  | 138, _ => exact exec_8a
  | 139, _ => exact exec_8b
  | 140, _ => exact exec_8c
  | 141, _ => exact exec_8d
  | 142, _ => exact exec_8e
  | 143, _ => exact exec_8f
  | 144, _ => exact exec_90
  | 145, _ => exact exec_91
  | 146, _ => exact exec_92
  | 147, _ => exact exec_93
  | 148, _ => exact exec_94
  | 149, _ => exact exec_95
  | 150, _ => exact exec_96
  | 151, _ => exact exec_97
  | 152, _ => exact exec_98
  | 153, _ => exact exec_99
  | 154, _ => exact exec_9a
  | 155, _ => exact exec_9b
  | 156, _ => exact exec_9c
  | 157, _ => exact exec_9d
  | 158, _ => exact exec_9e
  | 159, _ => exact exec_9f
  | 160, _ => exact exec_a0
  | 161, _ => exact exec_a1
  | 162, _ => exact exec_a2
  | 163, _ => exact exec_a3
  | 164, _ => exact exec_a4
  | 165, _ => exact exec_a5
  | 166, _ => exact exec_a6
  | 167, _ => exact exec_a7
  | 168, _ => exact exec_a8
  | 169, _ => exact exec_a9
  | 170, _ => exact exec_aa
  | 171, _ => exact exec_ab
  | 172, _ => exact exec_ac
  | 173, _ => exact exec_ad
  | 174, _ => exact exec_ae
  | 175, _ => exact exec_af
  | 176, _ => exact exec_b0
  | 177, _ => exact exec_b1
  | 178, _ => exact exec_b2
  | 179, _ => exact exec_b3
  | 180, _ => exact exec_b4
  | 181, _ => exact exec_b5
  | 182, _ => exact exec_b6
  | 183, _ => exact exec_b7
  | 184, _ => exact exec_b8
  | 185, _ => exact exec_b9
  | 186, _ => exact exec_ba
  | 187, _ => exact exec_bb
  | 188, _ => exact exec_bc
  | 189, _ => exact exec_bd
  | 190, _ => exact exec_be
  | 191, _ => exact exec_bf
  | 192, _ => exact exec_c0
  | 193, _ => exact exec_c1
  | 194, _ => exact exec_c2
  | 195, _ => exact exec_c3
  | 196, _ => exact exec_c4
  | 197, _ => exact exec_c5
  | 198, _ => exact exec_c6
  | 199, _ => exact exec_c7
  | 200, _ => exact exec_c8
  | 201, _ => exact exec_c9
  | 202, _ => exact exec_ca
  | 203, _ => exact exec_cb
  | 204, _ => exact exec_cc
  | 205, _ => exact exec_cd
  | 206, _ => exact exec_ce
  | 207, _ => exact exec_cf
  | 208, _ => exact exec_d0
  | 209, _ => exact exec_d1
  | 210, _ => exact exec_d2
  | 211, _ => exact exec_d3
  | 212, _ => exact exec_d4
  | 213, _ => exact exec_d5
  | 214, _ => exact exec_d6
  | 215, _ => exact exec_d7
  | 216, _ => exact exec_d8
  | 217, _ => exact exec_d9
  | 218, _ => exact exec_da
  | 219, _ => exact exec_db
  | 220, _ => exact exec_dc
  | 221, _ => exact exec_dd
  | 222, _ => exact exec_de
  | 223, _ => exact exec_df
  | 224, _ => exact exec_e0
  | 225, _ => exact exec_e1
  | 226, _ => exact exec_e2
  | 227, _ => exact exec_e3
  | 228, _ => exact exec_e4
  | 229, _ => exact exec_e5
  | 230, _ => exact exec_e6
  | 231, _ => exact exec_e7
  | 232, _ => exact exec_e8
  | 233, _ => exact exec_e9
  | 234, _ => exact exec_ea
  | 235, _ => exact exec_eb
  | 236, _ => exact exec_ec
  | 237, _ => exact exec_ed
  | 238, _ => exact exec_ee
  | 239, _ => exact exec_ef
  | 240, _ => exact exec_f0
  | 241, _ => exact exec_f1
  | 242, _ => exact exec_f2
  | 243, _ => exact exec_f3
  | 244, _ => exact exec_f4
  | 245, _ => exact exec_f5
  | 246, _ => exact exec_f6
  | 247, _ => exact exec_f7
  | 248, _ => exact exec_f8
  | 249, _ => exact exec_f9
  | 250, _ => exact exec_fa
  | 251, _ => exact exec_fb
  | 252, _ => exact exec_fc
  | 253, _ => exact exec_fd
  | 254, _ => exact exec_fe
  | 255, _ => exact exec_ff
  | n + 256, h => exact absurd h (by omega)

theorem stepTail (op : UInt8) : WSim (CPU.stepTail (σ := NES) op) (CPU.stepTail (σ := Watch) op) := by
  unfold CPU.stepTail
  refine WSim.bind (exec op) (fun _ => ?_)
  wsim_tac

theorem step : WSim (CPU.step (σ := NES)) (CPU.step (σ := Watch)) := by
  unfold CPU.step
  exact WSim.bind fetch stepTail

end WSim

/-- `Watch` and the NES after one instruction. -/
theorem step (w : Watch) : (CPU.step.run w).2.nes = (CPU.step.run w.nes).2 ∧
    ((CPU.step.run w).2.fault = true → w.fault = true ∨ (CPU.step.run w.nes).2.unmodelled = true) :=
  ⟨(WSim.step.2 w).2.1, (WSim.step.2 w).2.2⟩

theorem step_mono (s : NES) (h : s.unmodelled = true) : (CPU.step.run s).2.unmodelled = true :=
  WSim.uf_mono WSim.step.1 s h

theorem stepN_mono : ∀ (n : Nat) (s : NES), s.unmodelled = true → (stepN n s).unmodelled = true
  | 0, _, h => h
  | n + 1, s, h => stepN_mono n _ (step_mono s h)

/-- `n` instructions under the wrapper. -/
def wstepN : Nat → Watch → Watch
  | 0, w => w
  | n + 1, w => wstepN n (CPU.step.run w).2

theorem stepN (n : Nat) (w : Watch) : (wstepN n w).nes = Boot.stepN n w.nes ∧
    ((wstepN n w).fault = true → w.fault = true ∨ (Boot.stepN n w.nes).unmodelled = true) := by
  induction n generalizing w with
  | zero => exact ⟨rfl, fun h => Or.inl h⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := step w
    obtain ⟨g1, g2⟩ := ih (CPU.step.run w).2
    simp only [wstepN, Boot.stepN]
    rw [h1] at g1 g2
    refine ⟨g1, fun hf => ?_⟩
    rcases g2 hf with h | h
    · rcases h2 h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (stepN_mono n _ h')
    · exact Or.inr h

theorem go_mono : ∀ (k : Nat) (s : NES), s.unmodelled = true → (NES.frame.go k s).unmodelled = true
  | 0, _, _ => rfl
  | k + 1, s, h => by
    simp only [NES.frame.go]
    split
    · exact h
    · exact go_mono k _ (step_mono s h)

theorem go (k : Nat) (w : Watch) : (Watch.frame.go k w).nes = NES.frame.go k w.nes ∧
    ((Watch.frame.go k w).fault = true → w.fault = true ∨ (NES.frame.go k w.nes).unmodelled = true) := by
  induction k generalizing w with
  | zero => exact ⟨rfl, fun _ => Or.inr rfl⟩
  | succ k ih =>
    simp only [Watch.frame.go, NES.frame.go]
    by_cases hd : w.nes.frameDone = true
    · simp only [hd, ↓reduceIte]
      exact ⟨trivial, fun h => Or.inl h⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2⟩ := step w
      obtain ⟨g1, g2⟩ := ih (CPU.step.run w).2
      rw [h1] at g1 g2
      refine ⟨g1, fun hf => ?_⟩
      rcases g2 hf with h | h
      · rcases h2 h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (go_mono k _ h')
      · exact Or.inr h

theorem frame (b : UInt8) (w : Watch) : (Watch.frame b w).nes = NES.frame b 0 w.nes ∧
    ((Watch.frame b w).fault = true → w.fault = true ∨ (NES.frame b 0 w.nes).unmodelled = true) := by
  obtain ⟨n, f⟩ := w
  exact go NES.frameFuel _

theorem frame_mono (b : UInt8) (s : NES) (h : s.unmodelled = true) : (NES.frame b 0 s).unmodelled = true :=
  go_mono _ _ h

theorem runFrames_mono : ∀ (inputs : List UInt8) (s : NES), s.unmodelled = true →
    (NES.runFrames inputs s).unmodelled = true
  | [], _, h => h
  | b :: l, s, h => runFrames_mono l (NES.frame b 0 s) (frame_mono b s h)

theorem runFrames (inputs : List UInt8) (w : Watch) :
    (Watch.runFrames inputs w).nes = NES.runFrames inputs w.nes ∧
    ((Watch.runFrames inputs w).fault = true → w.fault = true ∨ (NES.runFrames inputs w.nes).unmodelled = true) := by
  induction inputs generalizing w with
  | nil => exact ⟨rfl, fun h => Or.inl h⟩
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := frame b w
    obtain ⟨g1, g2⟩ := ih (Watch.frame b w)
    show (Watch.runFrames l (Watch.frame b w)).nes = NES.runFrames l (NES.frame b 0 w.nes) ∧ _
    rw [h1] at g1 g2
    refine ⟨g1, fun hf => ?_⟩
    rcases g2 hf with h | h
    · rcases h2 h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (runFrames_mono l _ h')
    · exact Or.inr h

/-- **No CPU-side fault without `unmodelled`.** -/
theorem cpuFault_of_unmodelled (inputs : List UInt8)
    (h : (NES.runFrames inputs Smb.initial).unmodelled = false) : cpuFault inputs = false := by
  cases hf : cpuFault inputs with
  | false => rfl
  | true =>
    rcases (runFrames inputs ⟨Smb.initial, false⟩).2 hf with h' | h'
    · cases h'
    · rw [h] at h'; cases h'

/-- On a run that stays in the model, the wrapper's state is the NES's with no fault. -/
theorem runFrames_clean (inputs : List UInt8)
    (h : (NES.runFrames inputs Smb.initial).unmodelled = false) :
    Watch.runFrames inputs ⟨Smb.initial, false⟩ = ⟨NES.runFrames inputs Smb.initial, false⟩ := by
  have e := (runFrames inputs ⟨Smb.initial, false⟩).1
  have f := cpuFault_of_unmodelled inputs h
  unfold cpuFault at f
  cases hw : Watch.runFrames inputs ⟨Smb.initial, false⟩ with
  | mk n g => rw [hw] at e f; simp only at e f; rw [e, f]

end Smb.Boot.WatchSim
