import Smb.Boot.Watch

/-! Every opcode on the NES is followed by the same opcode under `Watch` (generated). -/
namespace Smb.Boot.WatchSim.WSim
open Smb Smb.Plan

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem exec_00 : WSim (CPU.exec (σ := NES) 0x00) (CPU.exec (σ := Watch) 0x00) := by wsim_tac
theorem exec_01 : WSim (CPU.exec (σ := NES) 0x01) (CPU.exec (σ := Watch) 0x01) := by wsim_tac
theorem exec_02 : WSim (CPU.exec (σ := NES) 0x02) (CPU.exec (σ := Watch) 0x02) := by wsim_tac
theorem exec_03 : WSim (CPU.exec (σ := NES) 0x03) (CPU.exec (σ := Watch) 0x03) := by wsim_tac
theorem exec_04 : WSim (CPU.exec (σ := NES) 0x04) (CPU.exec (σ := Watch) 0x04) := by wsim_tac
theorem exec_05 : WSim (CPU.exec (σ := NES) 0x05) (CPU.exec (σ := Watch) 0x05) := by wsim_tac
theorem exec_06 : WSim (CPU.exec (σ := NES) 0x06) (CPU.exec (σ := Watch) 0x06) := by wsim_tac
theorem exec_07 : WSim (CPU.exec (σ := NES) 0x07) (CPU.exec (σ := Watch) 0x07) := by wsim_tac
theorem exec_08 : WSim (CPU.exec (σ := NES) 0x08) (CPU.exec (σ := Watch) 0x08) := by wsim_tac
theorem exec_09 : WSim (CPU.exec (σ := NES) 0x09) (CPU.exec (σ := Watch) 0x09) := by wsim_tac
theorem exec_0a : WSim (CPU.exec (σ := NES) 0x0A) (CPU.exec (σ := Watch) 0x0A) := by wsim_tac
theorem exec_0b : WSim (CPU.exec (σ := NES) 0x0B) (CPU.exec (σ := Watch) 0x0B) := by wsim_tac
theorem exec_0c : WSim (CPU.exec (σ := NES) 0x0C) (CPU.exec (σ := Watch) 0x0C) := by wsim_tac
theorem exec_0d : WSim (CPU.exec (σ := NES) 0x0D) (CPU.exec (σ := Watch) 0x0D) := by wsim_tac
theorem exec_0e : WSim (CPU.exec (σ := NES) 0x0E) (CPU.exec (σ := Watch) 0x0E) := by wsim_tac
theorem exec_0f : WSim (CPU.exec (σ := NES) 0x0F) (CPU.exec (σ := Watch) 0x0F) := by wsim_tac
theorem exec_10 : WSim (CPU.exec (σ := NES) 0x10) (CPU.exec (σ := Watch) 0x10) := by wsim_tac
theorem exec_11 : WSim (CPU.exec (σ := NES) 0x11) (CPU.exec (σ := Watch) 0x11) := by wsim_tac
theorem exec_12 : WSim (CPU.exec (σ := NES) 0x12) (CPU.exec (σ := Watch) 0x12) := by wsim_tac
theorem exec_13 : WSim (CPU.exec (σ := NES) 0x13) (CPU.exec (σ := Watch) 0x13) := by wsim_tac
theorem exec_14 : WSim (CPU.exec (σ := NES) 0x14) (CPU.exec (σ := Watch) 0x14) := by wsim_tac
theorem exec_15 : WSim (CPU.exec (σ := NES) 0x15) (CPU.exec (σ := Watch) 0x15) := by wsim_tac
theorem exec_16 : WSim (CPU.exec (σ := NES) 0x16) (CPU.exec (σ := Watch) 0x16) := by wsim_tac
theorem exec_17 : WSim (CPU.exec (σ := NES) 0x17) (CPU.exec (σ := Watch) 0x17) := by wsim_tac
theorem exec_18 : WSim (CPU.exec (σ := NES) 0x18) (CPU.exec (σ := Watch) 0x18) := by wsim_tac
theorem exec_19 : WSim (CPU.exec (σ := NES) 0x19) (CPU.exec (σ := Watch) 0x19) := by wsim_tac
theorem exec_1a : WSim (CPU.exec (σ := NES) 0x1A) (CPU.exec (σ := Watch) 0x1A) := by wsim_tac
theorem exec_1b : WSim (CPU.exec (σ := NES) 0x1B) (CPU.exec (σ := Watch) 0x1B) := by wsim_tac
theorem exec_1c : WSim (CPU.exec (σ := NES) 0x1C) (CPU.exec (σ := Watch) 0x1C) := by wsim_tac
theorem exec_1d : WSim (CPU.exec (σ := NES) 0x1D) (CPU.exec (σ := Watch) 0x1D) := by wsim_tac
theorem exec_1e : WSim (CPU.exec (σ := NES) 0x1E) (CPU.exec (σ := Watch) 0x1E) := by wsim_tac
theorem exec_1f : WSim (CPU.exec (σ := NES) 0x1F) (CPU.exec (σ := Watch) 0x1F) := by wsim_tac
theorem exec_20 : WSim (CPU.exec (σ := NES) 0x20) (CPU.exec (σ := Watch) 0x20) := by wsim_tac
theorem exec_21 : WSim (CPU.exec (σ := NES) 0x21) (CPU.exec (σ := Watch) 0x21) := by wsim_tac
theorem exec_22 : WSim (CPU.exec (σ := NES) 0x22) (CPU.exec (σ := Watch) 0x22) := by wsim_tac
theorem exec_23 : WSim (CPU.exec (σ := NES) 0x23) (CPU.exec (σ := Watch) 0x23) := by wsim_tac
theorem exec_24 : WSim (CPU.exec (σ := NES) 0x24) (CPU.exec (σ := Watch) 0x24) := by wsim_tac
theorem exec_25 : WSim (CPU.exec (σ := NES) 0x25) (CPU.exec (σ := Watch) 0x25) := by wsim_tac
theorem exec_26 : WSim (CPU.exec (σ := NES) 0x26) (CPU.exec (σ := Watch) 0x26) := by wsim_tac
theorem exec_27 : WSim (CPU.exec (σ := NES) 0x27) (CPU.exec (σ := Watch) 0x27) := by wsim_tac
theorem exec_28 : WSim (CPU.exec (σ := NES) 0x28) (CPU.exec (σ := Watch) 0x28) := by wsim_tac
theorem exec_29 : WSim (CPU.exec (σ := NES) 0x29) (CPU.exec (σ := Watch) 0x29) := by wsim_tac
theorem exec_2a : WSim (CPU.exec (σ := NES) 0x2A) (CPU.exec (σ := Watch) 0x2A) := by wsim_tac
theorem exec_2b : WSim (CPU.exec (σ := NES) 0x2B) (CPU.exec (σ := Watch) 0x2B) := by wsim_tac
theorem exec_2c : WSim (CPU.exec (σ := NES) 0x2C) (CPU.exec (σ := Watch) 0x2C) := by wsim_tac
theorem exec_2d : WSim (CPU.exec (σ := NES) 0x2D) (CPU.exec (σ := Watch) 0x2D) := by wsim_tac
theorem exec_2e : WSim (CPU.exec (σ := NES) 0x2E) (CPU.exec (σ := Watch) 0x2E) := by wsim_tac
theorem exec_2f : WSim (CPU.exec (σ := NES) 0x2F) (CPU.exec (σ := Watch) 0x2F) := by wsim_tac
theorem exec_30 : WSim (CPU.exec (σ := NES) 0x30) (CPU.exec (σ := Watch) 0x30) := by wsim_tac
theorem exec_31 : WSim (CPU.exec (σ := NES) 0x31) (CPU.exec (σ := Watch) 0x31) := by wsim_tac
theorem exec_32 : WSim (CPU.exec (σ := NES) 0x32) (CPU.exec (σ := Watch) 0x32) := by wsim_tac
theorem exec_33 : WSim (CPU.exec (σ := NES) 0x33) (CPU.exec (σ := Watch) 0x33) := by wsim_tac
theorem exec_34 : WSim (CPU.exec (σ := NES) 0x34) (CPU.exec (σ := Watch) 0x34) := by wsim_tac
theorem exec_35 : WSim (CPU.exec (σ := NES) 0x35) (CPU.exec (σ := Watch) 0x35) := by wsim_tac
theorem exec_36 : WSim (CPU.exec (σ := NES) 0x36) (CPU.exec (σ := Watch) 0x36) := by wsim_tac
theorem exec_37 : WSim (CPU.exec (σ := NES) 0x37) (CPU.exec (σ := Watch) 0x37) := by wsim_tac
theorem exec_38 : WSim (CPU.exec (σ := NES) 0x38) (CPU.exec (σ := Watch) 0x38) := by wsim_tac
theorem exec_39 : WSim (CPU.exec (σ := NES) 0x39) (CPU.exec (σ := Watch) 0x39) := by wsim_tac
theorem exec_3a : WSim (CPU.exec (σ := NES) 0x3A) (CPU.exec (σ := Watch) 0x3A) := by wsim_tac
theorem exec_3b : WSim (CPU.exec (σ := NES) 0x3B) (CPU.exec (σ := Watch) 0x3B) := by wsim_tac
theorem exec_3c : WSim (CPU.exec (σ := NES) 0x3C) (CPU.exec (σ := Watch) 0x3C) := by wsim_tac
theorem exec_3d : WSim (CPU.exec (σ := NES) 0x3D) (CPU.exec (σ := Watch) 0x3D) := by wsim_tac
theorem exec_3e : WSim (CPU.exec (σ := NES) 0x3E) (CPU.exec (σ := Watch) 0x3E) := by wsim_tac
theorem exec_3f : WSim (CPU.exec (σ := NES) 0x3F) (CPU.exec (σ := Watch) 0x3F) := by wsim_tac

end Smb.Boot.WatchSim.WSim
