import Smb.Routine.TaintNes

/-! Every opcode's execution on `NES` is followed by its execution on the tainted machine `TN`. -/
namespace Smb.Routine.TaintNes.TSim
open Smb

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem exec_80 : TSim (CPU.exec (σ := NES) 0x80) (CPU.exec (σ := TN) 0x80) := by tsim_tac
theorem exec_81 : TSim (CPU.exec (σ := NES) 0x81) (CPU.exec (σ := TN) 0x81) := by tsim_tac
theorem exec_82 : TSim (CPU.exec (σ := NES) 0x82) (CPU.exec (σ := TN) 0x82) := by tsim_tac
theorem exec_83 : TSim (CPU.exec (σ := NES) 0x83) (CPU.exec (σ := TN) 0x83) := by tsim_tac
theorem exec_84 : TSim (CPU.exec (σ := NES) 0x84) (CPU.exec (σ := TN) 0x84) := by tsim_tac
theorem exec_85 : TSim (CPU.exec (σ := NES) 0x85) (CPU.exec (σ := TN) 0x85) := by tsim_tac
theorem exec_86 : TSim (CPU.exec (σ := NES) 0x86) (CPU.exec (σ := TN) 0x86) := by tsim_tac
theorem exec_87 : TSim (CPU.exec (σ := NES) 0x87) (CPU.exec (σ := TN) 0x87) := by tsim_tac
theorem exec_88 : TSim (CPU.exec (σ := NES) 0x88) (CPU.exec (σ := TN) 0x88) := by tsim_tac
theorem exec_89 : TSim (CPU.exec (σ := NES) 0x89) (CPU.exec (σ := TN) 0x89) := by tsim_tac
theorem exec_8a : TSim (CPU.exec (σ := NES) 0x8A) (CPU.exec (σ := TN) 0x8A) := by tsim_tac
theorem exec_8b : TSim (CPU.exec (σ := NES) 0x8B) (CPU.exec (σ := TN) 0x8B) := by tsim_tac
theorem exec_8c : TSim (CPU.exec (σ := NES) 0x8C) (CPU.exec (σ := TN) 0x8C) := by tsim_tac
theorem exec_8d : TSim (CPU.exec (σ := NES) 0x8D) (CPU.exec (σ := TN) 0x8D) := by tsim_tac
theorem exec_8e : TSim (CPU.exec (σ := NES) 0x8E) (CPU.exec (σ := TN) 0x8E) := by tsim_tac
theorem exec_8f : TSim (CPU.exec (σ := NES) 0x8F) (CPU.exec (σ := TN) 0x8F) := by tsim_tac
theorem exec_90 : TSim (CPU.exec (σ := NES) 0x90) (CPU.exec (σ := TN) 0x90) := by tsim_tac
theorem exec_91 : TSim (CPU.exec (σ := NES) 0x91) (CPU.exec (σ := TN) 0x91) := by tsim_tac
theorem exec_92 : TSim (CPU.exec (σ := NES) 0x92) (CPU.exec (σ := TN) 0x92) := by tsim_tac
theorem exec_93 : TSim (CPU.exec (σ := NES) 0x93) (CPU.exec (σ := TN) 0x93) := by tsim_tac
theorem exec_94 : TSim (CPU.exec (σ := NES) 0x94) (CPU.exec (σ := TN) 0x94) := by tsim_tac
theorem exec_95 : TSim (CPU.exec (σ := NES) 0x95) (CPU.exec (σ := TN) 0x95) := by tsim_tac
theorem exec_96 : TSim (CPU.exec (σ := NES) 0x96) (CPU.exec (σ := TN) 0x96) := by tsim_tac
theorem exec_97 : TSim (CPU.exec (σ := NES) 0x97) (CPU.exec (σ := TN) 0x97) := by tsim_tac
theorem exec_98 : TSim (CPU.exec (σ := NES) 0x98) (CPU.exec (σ := TN) 0x98) := by tsim_tac
theorem exec_99 : TSim (CPU.exec (σ := NES) 0x99) (CPU.exec (σ := TN) 0x99) := by tsim_tac
theorem exec_9a : TSim (CPU.exec (σ := NES) 0x9A) (CPU.exec (σ := TN) 0x9A) := by tsim_tac
theorem exec_9b : TSim (CPU.exec (σ := NES) 0x9B) (CPU.exec (σ := TN) 0x9B) := by tsim_tac
theorem exec_9c : TSim (CPU.exec (σ := NES) 0x9C) (CPU.exec (σ := TN) 0x9C) := by tsim_tac
theorem exec_9d : TSim (CPU.exec (σ := NES) 0x9D) (CPU.exec (σ := TN) 0x9D) := by tsim_tac
theorem exec_9e : TSim (CPU.exec (σ := NES) 0x9E) (CPU.exec (σ := TN) 0x9E) := by tsim_tac
theorem exec_9f : TSim (CPU.exec (σ := NES) 0x9F) (CPU.exec (σ := TN) 0x9F) := by tsim_tac
theorem exec_a0 : TSim (CPU.exec (σ := NES) 0xA0) (CPU.exec (σ := TN) 0xA0) := by tsim_tac
theorem exec_a1 : TSim (CPU.exec (σ := NES) 0xA1) (CPU.exec (σ := TN) 0xA1) := by tsim_tac
theorem exec_a2 : TSim (CPU.exec (σ := NES) 0xA2) (CPU.exec (σ := TN) 0xA2) := by tsim_tac
theorem exec_a3 : TSim (CPU.exec (σ := NES) 0xA3) (CPU.exec (σ := TN) 0xA3) := by tsim_tac
theorem exec_a4 : TSim (CPU.exec (σ := NES) 0xA4) (CPU.exec (σ := TN) 0xA4) := by tsim_tac
theorem exec_a5 : TSim (CPU.exec (σ := NES) 0xA5) (CPU.exec (σ := TN) 0xA5) := by tsim_tac
theorem exec_a6 : TSim (CPU.exec (σ := NES) 0xA6) (CPU.exec (σ := TN) 0xA6) := by tsim_tac
theorem exec_a7 : TSim (CPU.exec (σ := NES) 0xA7) (CPU.exec (σ := TN) 0xA7) := by tsim_tac
theorem exec_a8 : TSim (CPU.exec (σ := NES) 0xA8) (CPU.exec (σ := TN) 0xA8) := by tsim_tac
theorem exec_a9 : TSim (CPU.exec (σ := NES) 0xA9) (CPU.exec (σ := TN) 0xA9) := by tsim_tac
theorem exec_aa : TSim (CPU.exec (σ := NES) 0xAA) (CPU.exec (σ := TN) 0xAA) := by tsim_tac
theorem exec_ab : TSim (CPU.exec (σ := NES) 0xAB) (CPU.exec (σ := TN) 0xAB) := by tsim_tac
theorem exec_ac : TSim (CPU.exec (σ := NES) 0xAC) (CPU.exec (σ := TN) 0xAC) := by tsim_tac
theorem exec_ad : TSim (CPU.exec (σ := NES) 0xAD) (CPU.exec (σ := TN) 0xAD) := by tsim_tac
theorem exec_ae : TSim (CPU.exec (σ := NES) 0xAE) (CPU.exec (σ := TN) 0xAE) := by tsim_tac
theorem exec_af : TSim (CPU.exec (σ := NES) 0xAF) (CPU.exec (σ := TN) 0xAF) := by tsim_tac
theorem exec_b0 : TSim (CPU.exec (σ := NES) 0xB0) (CPU.exec (σ := TN) 0xB0) := by tsim_tac
theorem exec_b1 : TSim (CPU.exec (σ := NES) 0xB1) (CPU.exec (σ := TN) 0xB1) := by tsim_tac
theorem exec_b2 : TSim (CPU.exec (σ := NES) 0xB2) (CPU.exec (σ := TN) 0xB2) := by tsim_tac
theorem exec_b3 : TSim (CPU.exec (σ := NES) 0xB3) (CPU.exec (σ := TN) 0xB3) := by tsim_tac
theorem exec_b4 : TSim (CPU.exec (σ := NES) 0xB4) (CPU.exec (σ := TN) 0xB4) := by tsim_tac
theorem exec_b5 : TSim (CPU.exec (σ := NES) 0xB5) (CPU.exec (σ := TN) 0xB5) := by tsim_tac
theorem exec_b6 : TSim (CPU.exec (σ := NES) 0xB6) (CPU.exec (σ := TN) 0xB6) := by tsim_tac
theorem exec_b7 : TSim (CPU.exec (σ := NES) 0xB7) (CPU.exec (σ := TN) 0xB7) := by tsim_tac
theorem exec_b8 : TSim (CPU.exec (σ := NES) 0xB8) (CPU.exec (σ := TN) 0xB8) := by tsim_tac
theorem exec_b9 : TSim (CPU.exec (σ := NES) 0xB9) (CPU.exec (σ := TN) 0xB9) := by tsim_tac
theorem exec_ba : TSim (CPU.exec (σ := NES) 0xBA) (CPU.exec (σ := TN) 0xBA) := by tsim_tac
theorem exec_bb : TSim (CPU.exec (σ := NES) 0xBB) (CPU.exec (σ := TN) 0xBB) := by tsim_tac
theorem exec_bc : TSim (CPU.exec (σ := NES) 0xBC) (CPU.exec (σ := TN) 0xBC) := by tsim_tac
theorem exec_bd : TSim (CPU.exec (σ := NES) 0xBD) (CPU.exec (σ := TN) 0xBD) := by tsim_tac
theorem exec_be : TSim (CPU.exec (σ := NES) 0xBE) (CPU.exec (σ := TN) 0xBE) := by tsim_tac
theorem exec_bf : TSim (CPU.exec (σ := NES) 0xBF) (CPU.exec (σ := TN) 0xBF) := by tsim_tac

end Smb.Routine.TaintNes.TSim
