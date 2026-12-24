import Smb.Boot.Watch

/-! Every opcode on the NES is followed by the same opcode under `Watch` (generated). -/
namespace Smb.Boot.WatchSim.WSim
open Smb Smb.Plan

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem exec_80 : WSim (CPU.exec (σ := NES) 0x80) (CPU.exec (σ := Watch) 0x80) := by wsim_tac
theorem exec_81 : WSim (CPU.exec (σ := NES) 0x81) (CPU.exec (σ := Watch) 0x81) := by wsim_tac
theorem exec_82 : WSim (CPU.exec (σ := NES) 0x82) (CPU.exec (σ := Watch) 0x82) := by wsim_tac
theorem exec_83 : WSim (CPU.exec (σ := NES) 0x83) (CPU.exec (σ := Watch) 0x83) := by wsim_tac
theorem exec_84 : WSim (CPU.exec (σ := NES) 0x84) (CPU.exec (σ := Watch) 0x84) := by wsim_tac
theorem exec_85 : WSim (CPU.exec (σ := NES) 0x85) (CPU.exec (σ := Watch) 0x85) := by wsim_tac
theorem exec_86 : WSim (CPU.exec (σ := NES) 0x86) (CPU.exec (σ := Watch) 0x86) := by wsim_tac
theorem exec_87 : WSim (CPU.exec (σ := NES) 0x87) (CPU.exec (σ := Watch) 0x87) := by wsim_tac
theorem exec_88 : WSim (CPU.exec (σ := NES) 0x88) (CPU.exec (σ := Watch) 0x88) := by wsim_tac
theorem exec_89 : WSim (CPU.exec (σ := NES) 0x89) (CPU.exec (σ := Watch) 0x89) := by wsim_tac
theorem exec_8a : WSim (CPU.exec (σ := NES) 0x8A) (CPU.exec (σ := Watch) 0x8A) := by wsim_tac
theorem exec_8b : WSim (CPU.exec (σ := NES) 0x8B) (CPU.exec (σ := Watch) 0x8B) := by wsim_tac
theorem exec_8c : WSim (CPU.exec (σ := NES) 0x8C) (CPU.exec (σ := Watch) 0x8C) := by wsim_tac
theorem exec_8d : WSim (CPU.exec (σ := NES) 0x8D) (CPU.exec (σ := Watch) 0x8D) := by wsim_tac
theorem exec_8e : WSim (CPU.exec (σ := NES) 0x8E) (CPU.exec (σ := Watch) 0x8E) := by wsim_tac
theorem exec_8f : WSim (CPU.exec (σ := NES) 0x8F) (CPU.exec (σ := Watch) 0x8F) := by wsim_tac
theorem exec_90 : WSim (CPU.exec (σ := NES) 0x90) (CPU.exec (σ := Watch) 0x90) := by wsim_tac
theorem exec_91 : WSim (CPU.exec (σ := NES) 0x91) (CPU.exec (σ := Watch) 0x91) := by wsim_tac
theorem exec_92 : WSim (CPU.exec (σ := NES) 0x92) (CPU.exec (σ := Watch) 0x92) := by wsim_tac
theorem exec_93 : WSim (CPU.exec (σ := NES) 0x93) (CPU.exec (σ := Watch) 0x93) := by wsim_tac
theorem exec_94 : WSim (CPU.exec (σ := NES) 0x94) (CPU.exec (σ := Watch) 0x94) := by wsim_tac
theorem exec_95 : WSim (CPU.exec (σ := NES) 0x95) (CPU.exec (σ := Watch) 0x95) := by wsim_tac
theorem exec_96 : WSim (CPU.exec (σ := NES) 0x96) (CPU.exec (σ := Watch) 0x96) := by wsim_tac
theorem exec_97 : WSim (CPU.exec (σ := NES) 0x97) (CPU.exec (σ := Watch) 0x97) := by wsim_tac
theorem exec_98 : WSim (CPU.exec (σ := NES) 0x98) (CPU.exec (σ := Watch) 0x98) := by wsim_tac
theorem exec_99 : WSim (CPU.exec (σ := NES) 0x99) (CPU.exec (σ := Watch) 0x99) := by wsim_tac
theorem exec_9a : WSim (CPU.exec (σ := NES) 0x9A) (CPU.exec (σ := Watch) 0x9A) := by wsim_tac
theorem exec_9b : WSim (CPU.exec (σ := NES) 0x9B) (CPU.exec (σ := Watch) 0x9B) := by wsim_tac
theorem exec_9c : WSim (CPU.exec (σ := NES) 0x9C) (CPU.exec (σ := Watch) 0x9C) := by wsim_tac
theorem exec_9d : WSim (CPU.exec (σ := NES) 0x9D) (CPU.exec (σ := Watch) 0x9D) := by wsim_tac
theorem exec_9e : WSim (CPU.exec (σ := NES) 0x9E) (CPU.exec (σ := Watch) 0x9E) := by wsim_tac
theorem exec_9f : WSim (CPU.exec (σ := NES) 0x9F) (CPU.exec (σ := Watch) 0x9F) := by wsim_tac
theorem exec_a0 : WSim (CPU.exec (σ := NES) 0xA0) (CPU.exec (σ := Watch) 0xA0) := by wsim_tac
theorem exec_a1 : WSim (CPU.exec (σ := NES) 0xA1) (CPU.exec (σ := Watch) 0xA1) := by wsim_tac
theorem exec_a2 : WSim (CPU.exec (σ := NES) 0xA2) (CPU.exec (σ := Watch) 0xA2) := by wsim_tac
theorem exec_a3 : WSim (CPU.exec (σ := NES) 0xA3) (CPU.exec (σ := Watch) 0xA3) := by wsim_tac
theorem exec_a4 : WSim (CPU.exec (σ := NES) 0xA4) (CPU.exec (σ := Watch) 0xA4) := by wsim_tac
theorem exec_a5 : WSim (CPU.exec (σ := NES) 0xA5) (CPU.exec (σ := Watch) 0xA5) := by wsim_tac
theorem exec_a6 : WSim (CPU.exec (σ := NES) 0xA6) (CPU.exec (σ := Watch) 0xA6) := by wsim_tac
theorem exec_a7 : WSim (CPU.exec (σ := NES) 0xA7) (CPU.exec (σ := Watch) 0xA7) := by wsim_tac
theorem exec_a8 : WSim (CPU.exec (σ := NES) 0xA8) (CPU.exec (σ := Watch) 0xA8) := by wsim_tac
theorem exec_a9 : WSim (CPU.exec (σ := NES) 0xA9) (CPU.exec (σ := Watch) 0xA9) := by wsim_tac
theorem exec_aa : WSim (CPU.exec (σ := NES) 0xAA) (CPU.exec (σ := Watch) 0xAA) := by wsim_tac
theorem exec_ab : WSim (CPU.exec (σ := NES) 0xAB) (CPU.exec (σ := Watch) 0xAB) := by wsim_tac
theorem exec_ac : WSim (CPU.exec (σ := NES) 0xAC) (CPU.exec (σ := Watch) 0xAC) := by wsim_tac
theorem exec_ad : WSim (CPU.exec (σ := NES) 0xAD) (CPU.exec (σ := Watch) 0xAD) := by wsim_tac
theorem exec_ae : WSim (CPU.exec (σ := NES) 0xAE) (CPU.exec (σ := Watch) 0xAE) := by wsim_tac
theorem exec_af : WSim (CPU.exec (σ := NES) 0xAF) (CPU.exec (σ := Watch) 0xAF) := by wsim_tac
theorem exec_b0 : WSim (CPU.exec (σ := NES) 0xB0) (CPU.exec (σ := Watch) 0xB0) := by wsim_tac
theorem exec_b1 : WSim (CPU.exec (σ := NES) 0xB1) (CPU.exec (σ := Watch) 0xB1) := by wsim_tac
theorem exec_b2 : WSim (CPU.exec (σ := NES) 0xB2) (CPU.exec (σ := Watch) 0xB2) := by wsim_tac
theorem exec_b3 : WSim (CPU.exec (σ := NES) 0xB3) (CPU.exec (σ := Watch) 0xB3) := by wsim_tac
theorem exec_b4 : WSim (CPU.exec (σ := NES) 0xB4) (CPU.exec (σ := Watch) 0xB4) := by wsim_tac
theorem exec_b5 : WSim (CPU.exec (σ := NES) 0xB5) (CPU.exec (σ := Watch) 0xB5) := by wsim_tac
theorem exec_b6 : WSim (CPU.exec (σ := NES) 0xB6) (CPU.exec (σ := Watch) 0xB6) := by wsim_tac
theorem exec_b7 : WSim (CPU.exec (σ := NES) 0xB7) (CPU.exec (σ := Watch) 0xB7) := by wsim_tac
theorem exec_b8 : WSim (CPU.exec (σ := NES) 0xB8) (CPU.exec (σ := Watch) 0xB8) := by wsim_tac
theorem exec_b9 : WSim (CPU.exec (σ := NES) 0xB9) (CPU.exec (σ := Watch) 0xB9) := by wsim_tac
theorem exec_ba : WSim (CPU.exec (σ := NES) 0xBA) (CPU.exec (σ := Watch) 0xBA) := by wsim_tac
theorem exec_bb : WSim (CPU.exec (σ := NES) 0xBB) (CPU.exec (σ := Watch) 0xBB) := by wsim_tac
theorem exec_bc : WSim (CPU.exec (σ := NES) 0xBC) (CPU.exec (σ := Watch) 0xBC) := by wsim_tac
theorem exec_bd : WSim (CPU.exec (σ := NES) 0xBD) (CPU.exec (σ := Watch) 0xBD) := by wsim_tac
theorem exec_be : WSim (CPU.exec (σ := NES) 0xBE) (CPU.exec (σ := Watch) 0xBE) := by wsim_tac
theorem exec_bf : WSim (CPU.exec (σ := NES) 0xBF) (CPU.exec (σ := Watch) 0xBF) := by wsim_tac

end Smb.Boot.WatchSim.WSim
