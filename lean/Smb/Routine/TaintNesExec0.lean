import Smb.Routine.TaintNes

/-! Every opcode's execution on `NES` is followed by its execution on the tainted machine `TN`. -/
namespace Smb.Routine.TaintNes.TSim
open Smb

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem exec_00 : TSim (CPU.exec (σ := NES) 0x00) (CPU.exec (σ := TN) 0x00) := by tsim_tac
theorem exec_01 : TSim (CPU.exec (σ := NES) 0x01) (CPU.exec (σ := TN) 0x01) := by tsim_tac
theorem exec_02 : TSim (CPU.exec (σ := NES) 0x02) (CPU.exec (σ := TN) 0x02) := by tsim_tac
theorem exec_03 : TSim (CPU.exec (σ := NES) 0x03) (CPU.exec (σ := TN) 0x03) := by tsim_tac
theorem exec_04 : TSim (CPU.exec (σ := NES) 0x04) (CPU.exec (σ := TN) 0x04) := by tsim_tac
theorem exec_05 : TSim (CPU.exec (σ := NES) 0x05) (CPU.exec (σ := TN) 0x05) := by tsim_tac
theorem exec_06 : TSim (CPU.exec (σ := NES) 0x06) (CPU.exec (σ := TN) 0x06) := by tsim_tac
theorem exec_07 : TSim (CPU.exec (σ := NES) 0x07) (CPU.exec (σ := TN) 0x07) := by tsim_tac
theorem exec_08 : TSim (CPU.exec (σ := NES) 0x08) (CPU.exec (σ := TN) 0x08) := by tsim_tac
theorem exec_09 : TSim (CPU.exec (σ := NES) 0x09) (CPU.exec (σ := TN) 0x09) := by tsim_tac
theorem exec_0a : TSim (CPU.exec (σ := NES) 0x0A) (CPU.exec (σ := TN) 0x0A) := by tsim_tac
theorem exec_0b : TSim (CPU.exec (σ := NES) 0x0B) (CPU.exec (σ := TN) 0x0B) := by tsim_tac
theorem exec_0c : TSim (CPU.exec (σ := NES) 0x0C) (CPU.exec (σ := TN) 0x0C) := by tsim_tac
theorem exec_0d : TSim (CPU.exec (σ := NES) 0x0D) (CPU.exec (σ := TN) 0x0D) := by tsim_tac
theorem exec_0e : TSim (CPU.exec (σ := NES) 0x0E) (CPU.exec (σ := TN) 0x0E) := by tsim_tac
theorem exec_0f : TSim (CPU.exec (σ := NES) 0x0F) (CPU.exec (σ := TN) 0x0F) := by tsim_tac
theorem exec_10 : TSim (CPU.exec (σ := NES) 0x10) (CPU.exec (σ := TN) 0x10) := by tsim_tac
theorem exec_11 : TSim (CPU.exec (σ := NES) 0x11) (CPU.exec (σ := TN) 0x11) := by tsim_tac
theorem exec_12 : TSim (CPU.exec (σ := NES) 0x12) (CPU.exec (σ := TN) 0x12) := by tsim_tac
theorem exec_13 : TSim (CPU.exec (σ := NES) 0x13) (CPU.exec (σ := TN) 0x13) := by tsim_tac
theorem exec_14 : TSim (CPU.exec (σ := NES) 0x14) (CPU.exec (σ := TN) 0x14) := by tsim_tac
theorem exec_15 : TSim (CPU.exec (σ := NES) 0x15) (CPU.exec (σ := TN) 0x15) := by tsim_tac
theorem exec_16 : TSim (CPU.exec (σ := NES) 0x16) (CPU.exec (σ := TN) 0x16) := by tsim_tac
theorem exec_17 : TSim (CPU.exec (σ := NES) 0x17) (CPU.exec (σ := TN) 0x17) := by tsim_tac
theorem exec_18 : TSim (CPU.exec (σ := NES) 0x18) (CPU.exec (σ := TN) 0x18) := by tsim_tac
theorem exec_19 : TSim (CPU.exec (σ := NES) 0x19) (CPU.exec (σ := TN) 0x19) := by tsim_tac
theorem exec_1a : TSim (CPU.exec (σ := NES) 0x1A) (CPU.exec (σ := TN) 0x1A) := by tsim_tac
theorem exec_1b : TSim (CPU.exec (σ := NES) 0x1B) (CPU.exec (σ := TN) 0x1B) := by tsim_tac
theorem exec_1c : TSim (CPU.exec (σ := NES) 0x1C) (CPU.exec (σ := TN) 0x1C) := by tsim_tac
theorem exec_1d : TSim (CPU.exec (σ := NES) 0x1D) (CPU.exec (σ := TN) 0x1D) := by tsim_tac
theorem exec_1e : TSim (CPU.exec (σ := NES) 0x1E) (CPU.exec (σ := TN) 0x1E) := by tsim_tac
theorem exec_1f : TSim (CPU.exec (σ := NES) 0x1F) (CPU.exec (σ := TN) 0x1F) := by tsim_tac
theorem exec_20 : TSim (CPU.exec (σ := NES) 0x20) (CPU.exec (σ := TN) 0x20) := by tsim_tac
theorem exec_21 : TSim (CPU.exec (σ := NES) 0x21) (CPU.exec (σ := TN) 0x21) := by tsim_tac
theorem exec_22 : TSim (CPU.exec (σ := NES) 0x22) (CPU.exec (σ := TN) 0x22) := by tsim_tac
theorem exec_23 : TSim (CPU.exec (σ := NES) 0x23) (CPU.exec (σ := TN) 0x23) := by tsim_tac
theorem exec_24 : TSim (CPU.exec (σ := NES) 0x24) (CPU.exec (σ := TN) 0x24) := by tsim_tac
theorem exec_25 : TSim (CPU.exec (σ := NES) 0x25) (CPU.exec (σ := TN) 0x25) := by tsim_tac
theorem exec_26 : TSim (CPU.exec (σ := NES) 0x26) (CPU.exec (σ := TN) 0x26) := by tsim_tac
theorem exec_27 : TSim (CPU.exec (σ := NES) 0x27) (CPU.exec (σ := TN) 0x27) := by tsim_tac
theorem exec_28 : TSim (CPU.exec (σ := NES) 0x28) (CPU.exec (σ := TN) 0x28) := by tsim_tac
theorem exec_29 : TSim (CPU.exec (σ := NES) 0x29) (CPU.exec (σ := TN) 0x29) := by tsim_tac
theorem exec_2a : TSim (CPU.exec (σ := NES) 0x2A) (CPU.exec (σ := TN) 0x2A) := by tsim_tac
theorem exec_2b : TSim (CPU.exec (σ := NES) 0x2B) (CPU.exec (σ := TN) 0x2B) := by tsim_tac
theorem exec_2c : TSim (CPU.exec (σ := NES) 0x2C) (CPU.exec (σ := TN) 0x2C) := by tsim_tac
theorem exec_2d : TSim (CPU.exec (σ := NES) 0x2D) (CPU.exec (σ := TN) 0x2D) := by tsim_tac
theorem exec_2e : TSim (CPU.exec (σ := NES) 0x2E) (CPU.exec (σ := TN) 0x2E) := by tsim_tac
theorem exec_2f : TSim (CPU.exec (σ := NES) 0x2F) (CPU.exec (σ := TN) 0x2F) := by tsim_tac
theorem exec_30 : TSim (CPU.exec (σ := NES) 0x30) (CPU.exec (σ := TN) 0x30) := by tsim_tac
theorem exec_31 : TSim (CPU.exec (σ := NES) 0x31) (CPU.exec (σ := TN) 0x31) := by tsim_tac
theorem exec_32 : TSim (CPU.exec (σ := NES) 0x32) (CPU.exec (σ := TN) 0x32) := by tsim_tac
theorem exec_33 : TSim (CPU.exec (σ := NES) 0x33) (CPU.exec (σ := TN) 0x33) := by tsim_tac
theorem exec_34 : TSim (CPU.exec (σ := NES) 0x34) (CPU.exec (σ := TN) 0x34) := by tsim_tac
theorem exec_35 : TSim (CPU.exec (σ := NES) 0x35) (CPU.exec (σ := TN) 0x35) := by tsim_tac
theorem exec_36 : TSim (CPU.exec (σ := NES) 0x36) (CPU.exec (σ := TN) 0x36) := by tsim_tac
theorem exec_37 : TSim (CPU.exec (σ := NES) 0x37) (CPU.exec (σ := TN) 0x37) := by tsim_tac
theorem exec_38 : TSim (CPU.exec (σ := NES) 0x38) (CPU.exec (σ := TN) 0x38) := by tsim_tac
theorem exec_39 : TSim (CPU.exec (σ := NES) 0x39) (CPU.exec (σ := TN) 0x39) := by tsim_tac
theorem exec_3a : TSim (CPU.exec (σ := NES) 0x3A) (CPU.exec (σ := TN) 0x3A) := by tsim_tac
theorem exec_3b : TSim (CPU.exec (σ := NES) 0x3B) (CPU.exec (σ := TN) 0x3B) := by tsim_tac
theorem exec_3c : TSim (CPU.exec (σ := NES) 0x3C) (CPU.exec (σ := TN) 0x3C) := by tsim_tac
theorem exec_3d : TSim (CPU.exec (σ := NES) 0x3D) (CPU.exec (σ := TN) 0x3D) := by tsim_tac
theorem exec_3e : TSim (CPU.exec (σ := NES) 0x3E) (CPU.exec (σ := TN) 0x3E) := by tsim_tac
theorem exec_3f : TSim (CPU.exec (σ := NES) 0x3F) (CPU.exec (σ := TN) 0x3F) := by tsim_tac

end Smb.Routine.TaintNes.TSim
