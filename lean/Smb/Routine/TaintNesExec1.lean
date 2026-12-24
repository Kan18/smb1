import Smb.Routine.TaintNes

/-! Every opcode's execution on `NES` is followed by its execution on the tainted machine `TN`. -/
namespace Smb.Routine.TaintNes.TSim
open Smb

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem exec_40 : TSim (CPU.exec (σ := NES) 0x40) (CPU.exec (σ := TN) 0x40) := by tsim_tac
theorem exec_41 : TSim (CPU.exec (σ := NES) 0x41) (CPU.exec (σ := TN) 0x41) := by tsim_tac
theorem exec_42 : TSim (CPU.exec (σ := NES) 0x42) (CPU.exec (σ := TN) 0x42) := by tsim_tac
theorem exec_43 : TSim (CPU.exec (σ := NES) 0x43) (CPU.exec (σ := TN) 0x43) := by tsim_tac
theorem exec_44 : TSim (CPU.exec (σ := NES) 0x44) (CPU.exec (σ := TN) 0x44) := by tsim_tac
theorem exec_45 : TSim (CPU.exec (σ := NES) 0x45) (CPU.exec (σ := TN) 0x45) := by tsim_tac
theorem exec_46 : TSim (CPU.exec (σ := NES) 0x46) (CPU.exec (σ := TN) 0x46) := by tsim_tac
theorem exec_47 : TSim (CPU.exec (σ := NES) 0x47) (CPU.exec (σ := TN) 0x47) := by tsim_tac
theorem exec_48 : TSim (CPU.exec (σ := NES) 0x48) (CPU.exec (σ := TN) 0x48) := by tsim_tac
theorem exec_49 : TSim (CPU.exec (σ := NES) 0x49) (CPU.exec (σ := TN) 0x49) := by tsim_tac
theorem exec_4a : TSim (CPU.exec (σ := NES) 0x4A) (CPU.exec (σ := TN) 0x4A) := by tsim_tac
theorem exec_4b : TSim (CPU.exec (σ := NES) 0x4B) (CPU.exec (σ := TN) 0x4B) := by tsim_tac
theorem exec_4c : TSim (CPU.exec (σ := NES) 0x4C) (CPU.exec (σ := TN) 0x4C) := by tsim_tac
theorem exec_4d : TSim (CPU.exec (σ := NES) 0x4D) (CPU.exec (σ := TN) 0x4D) := by tsim_tac
theorem exec_4e : TSim (CPU.exec (σ := NES) 0x4E) (CPU.exec (σ := TN) 0x4E) := by tsim_tac
theorem exec_4f : TSim (CPU.exec (σ := NES) 0x4F) (CPU.exec (σ := TN) 0x4F) := by tsim_tac
theorem exec_50 : TSim (CPU.exec (σ := NES) 0x50) (CPU.exec (σ := TN) 0x50) := by tsim_tac
theorem exec_51 : TSim (CPU.exec (σ := NES) 0x51) (CPU.exec (σ := TN) 0x51) := by tsim_tac
theorem exec_52 : TSim (CPU.exec (σ := NES) 0x52) (CPU.exec (σ := TN) 0x52) := by tsim_tac
theorem exec_53 : TSim (CPU.exec (σ := NES) 0x53) (CPU.exec (σ := TN) 0x53) := by tsim_tac
theorem exec_54 : TSim (CPU.exec (σ := NES) 0x54) (CPU.exec (σ := TN) 0x54) := by tsim_tac
theorem exec_55 : TSim (CPU.exec (σ := NES) 0x55) (CPU.exec (σ := TN) 0x55) := by tsim_tac
theorem exec_56 : TSim (CPU.exec (σ := NES) 0x56) (CPU.exec (σ := TN) 0x56) := by tsim_tac
theorem exec_57 : TSim (CPU.exec (σ := NES) 0x57) (CPU.exec (σ := TN) 0x57) := by tsim_tac
theorem exec_58 : TSim (CPU.exec (σ := NES) 0x58) (CPU.exec (σ := TN) 0x58) := by tsim_tac
theorem exec_59 : TSim (CPU.exec (σ := NES) 0x59) (CPU.exec (σ := TN) 0x59) := by tsim_tac
theorem exec_5a : TSim (CPU.exec (σ := NES) 0x5A) (CPU.exec (σ := TN) 0x5A) := by tsim_tac
theorem exec_5b : TSim (CPU.exec (σ := NES) 0x5B) (CPU.exec (σ := TN) 0x5B) := by tsim_tac
theorem exec_5c : TSim (CPU.exec (σ := NES) 0x5C) (CPU.exec (σ := TN) 0x5C) := by tsim_tac
theorem exec_5d : TSim (CPU.exec (σ := NES) 0x5D) (CPU.exec (σ := TN) 0x5D) := by tsim_tac
theorem exec_5e : TSim (CPU.exec (σ := NES) 0x5E) (CPU.exec (σ := TN) 0x5E) := by tsim_tac
theorem exec_5f : TSim (CPU.exec (σ := NES) 0x5F) (CPU.exec (σ := TN) 0x5F) := by tsim_tac
theorem exec_60 : TSim (CPU.exec (σ := NES) 0x60) (CPU.exec (σ := TN) 0x60) := by tsim_tac
theorem exec_61 : TSim (CPU.exec (σ := NES) 0x61) (CPU.exec (σ := TN) 0x61) := by tsim_tac
theorem exec_62 : TSim (CPU.exec (σ := NES) 0x62) (CPU.exec (σ := TN) 0x62) := by tsim_tac
theorem exec_63 : TSim (CPU.exec (σ := NES) 0x63) (CPU.exec (σ := TN) 0x63) := by tsim_tac
theorem exec_64 : TSim (CPU.exec (σ := NES) 0x64) (CPU.exec (σ := TN) 0x64) := by tsim_tac
theorem exec_65 : TSim (CPU.exec (σ := NES) 0x65) (CPU.exec (σ := TN) 0x65) := by tsim_tac
theorem exec_66 : TSim (CPU.exec (σ := NES) 0x66) (CPU.exec (σ := TN) 0x66) := by tsim_tac
theorem exec_67 : TSim (CPU.exec (σ := NES) 0x67) (CPU.exec (σ := TN) 0x67) := by tsim_tac
theorem exec_68 : TSim (CPU.exec (σ := NES) 0x68) (CPU.exec (σ := TN) 0x68) := by tsim_tac
theorem exec_69 : TSim (CPU.exec (σ := NES) 0x69) (CPU.exec (σ := TN) 0x69) := by tsim_tac
theorem exec_6a : TSim (CPU.exec (σ := NES) 0x6A) (CPU.exec (σ := TN) 0x6A) := by tsim_tac
theorem exec_6b : TSim (CPU.exec (σ := NES) 0x6B) (CPU.exec (σ := TN) 0x6B) := by tsim_tac
theorem exec_6c : TSim (CPU.exec (σ := NES) 0x6C) (CPU.exec (σ := TN) 0x6C) := by tsim_tac
theorem exec_6d : TSim (CPU.exec (σ := NES) 0x6D) (CPU.exec (σ := TN) 0x6D) := by tsim_tac
theorem exec_6e : TSim (CPU.exec (σ := NES) 0x6E) (CPU.exec (σ := TN) 0x6E) := by tsim_tac
theorem exec_6f : TSim (CPU.exec (σ := NES) 0x6F) (CPU.exec (σ := TN) 0x6F) := by tsim_tac
theorem exec_70 : TSim (CPU.exec (σ := NES) 0x70) (CPU.exec (σ := TN) 0x70) := by tsim_tac
theorem exec_71 : TSim (CPU.exec (σ := NES) 0x71) (CPU.exec (σ := TN) 0x71) := by tsim_tac
theorem exec_72 : TSim (CPU.exec (σ := NES) 0x72) (CPU.exec (σ := TN) 0x72) := by tsim_tac
theorem exec_73 : TSim (CPU.exec (σ := NES) 0x73) (CPU.exec (σ := TN) 0x73) := by tsim_tac
theorem exec_74 : TSim (CPU.exec (σ := NES) 0x74) (CPU.exec (σ := TN) 0x74) := by tsim_tac
theorem exec_75 : TSim (CPU.exec (σ := NES) 0x75) (CPU.exec (σ := TN) 0x75) := by tsim_tac
theorem exec_76 : TSim (CPU.exec (σ := NES) 0x76) (CPU.exec (σ := TN) 0x76) := by tsim_tac
theorem exec_77 : TSim (CPU.exec (σ := NES) 0x77) (CPU.exec (σ := TN) 0x77) := by tsim_tac
theorem exec_78 : TSim (CPU.exec (σ := NES) 0x78) (CPU.exec (σ := TN) 0x78) := by tsim_tac
theorem exec_79 : TSim (CPU.exec (σ := NES) 0x79) (CPU.exec (σ := TN) 0x79) := by tsim_tac
theorem exec_7a : TSim (CPU.exec (σ := NES) 0x7A) (CPU.exec (σ := TN) 0x7A) := by tsim_tac
theorem exec_7b : TSim (CPU.exec (σ := NES) 0x7B) (CPU.exec (σ := TN) 0x7B) := by tsim_tac
theorem exec_7c : TSim (CPU.exec (σ := NES) 0x7C) (CPU.exec (σ := TN) 0x7C) := by tsim_tac
theorem exec_7d : TSim (CPU.exec (σ := NES) 0x7D) (CPU.exec (σ := TN) 0x7D) := by tsim_tac
theorem exec_7e : TSim (CPU.exec (σ := NES) 0x7E) (CPU.exec (σ := TN) 0x7E) := by tsim_tac
theorem exec_7f : TSim (CPU.exec (σ := NES) 0x7F) (CPU.exec (σ := TN) 0x7F) := by tsim_tac

end Smb.Routine.TaintNes.TSim
