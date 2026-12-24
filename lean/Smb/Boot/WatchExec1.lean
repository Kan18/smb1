import Smb.Boot.Watch

/-! Every opcode on the NES is followed by the same opcode under `Watch` (generated). -/
namespace Smb.Boot.WatchSim.WSim
open Smb Smb.Plan

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem exec_40 : WSim (CPU.exec (σ := NES) 0x40) (CPU.exec (σ := Watch) 0x40) := by wsim_tac
theorem exec_41 : WSim (CPU.exec (σ := NES) 0x41) (CPU.exec (σ := Watch) 0x41) := by wsim_tac
theorem exec_42 : WSim (CPU.exec (σ := NES) 0x42) (CPU.exec (σ := Watch) 0x42) := by wsim_tac
theorem exec_43 : WSim (CPU.exec (σ := NES) 0x43) (CPU.exec (σ := Watch) 0x43) := by wsim_tac
theorem exec_44 : WSim (CPU.exec (σ := NES) 0x44) (CPU.exec (σ := Watch) 0x44) := by wsim_tac
theorem exec_45 : WSim (CPU.exec (σ := NES) 0x45) (CPU.exec (σ := Watch) 0x45) := by wsim_tac
theorem exec_46 : WSim (CPU.exec (σ := NES) 0x46) (CPU.exec (σ := Watch) 0x46) := by wsim_tac
theorem exec_47 : WSim (CPU.exec (σ := NES) 0x47) (CPU.exec (σ := Watch) 0x47) := by wsim_tac
theorem exec_48 : WSim (CPU.exec (σ := NES) 0x48) (CPU.exec (σ := Watch) 0x48) := by wsim_tac
theorem exec_49 : WSim (CPU.exec (σ := NES) 0x49) (CPU.exec (σ := Watch) 0x49) := by wsim_tac
theorem exec_4a : WSim (CPU.exec (σ := NES) 0x4A) (CPU.exec (σ := Watch) 0x4A) := by wsim_tac
theorem exec_4b : WSim (CPU.exec (σ := NES) 0x4B) (CPU.exec (σ := Watch) 0x4B) := by wsim_tac
theorem exec_4c : WSim (CPU.exec (σ := NES) 0x4C) (CPU.exec (σ := Watch) 0x4C) := by wsim_tac
theorem exec_4d : WSim (CPU.exec (σ := NES) 0x4D) (CPU.exec (σ := Watch) 0x4D) := by wsim_tac
theorem exec_4e : WSim (CPU.exec (σ := NES) 0x4E) (CPU.exec (σ := Watch) 0x4E) := by wsim_tac
theorem exec_4f : WSim (CPU.exec (σ := NES) 0x4F) (CPU.exec (σ := Watch) 0x4F) := by wsim_tac
theorem exec_50 : WSim (CPU.exec (σ := NES) 0x50) (CPU.exec (σ := Watch) 0x50) := by wsim_tac
theorem exec_51 : WSim (CPU.exec (σ := NES) 0x51) (CPU.exec (σ := Watch) 0x51) := by wsim_tac
theorem exec_52 : WSim (CPU.exec (σ := NES) 0x52) (CPU.exec (σ := Watch) 0x52) := by wsim_tac
theorem exec_53 : WSim (CPU.exec (σ := NES) 0x53) (CPU.exec (σ := Watch) 0x53) := by wsim_tac
theorem exec_54 : WSim (CPU.exec (σ := NES) 0x54) (CPU.exec (σ := Watch) 0x54) := by wsim_tac
theorem exec_55 : WSim (CPU.exec (σ := NES) 0x55) (CPU.exec (σ := Watch) 0x55) := by wsim_tac
theorem exec_56 : WSim (CPU.exec (σ := NES) 0x56) (CPU.exec (σ := Watch) 0x56) := by wsim_tac
theorem exec_57 : WSim (CPU.exec (σ := NES) 0x57) (CPU.exec (σ := Watch) 0x57) := by wsim_tac
theorem exec_58 : WSim (CPU.exec (σ := NES) 0x58) (CPU.exec (σ := Watch) 0x58) := by wsim_tac
theorem exec_59 : WSim (CPU.exec (σ := NES) 0x59) (CPU.exec (σ := Watch) 0x59) := by wsim_tac
theorem exec_5a : WSim (CPU.exec (σ := NES) 0x5A) (CPU.exec (σ := Watch) 0x5A) := by wsim_tac
theorem exec_5b : WSim (CPU.exec (σ := NES) 0x5B) (CPU.exec (σ := Watch) 0x5B) := by wsim_tac
theorem exec_5c : WSim (CPU.exec (σ := NES) 0x5C) (CPU.exec (σ := Watch) 0x5C) := by wsim_tac
theorem exec_5d : WSim (CPU.exec (σ := NES) 0x5D) (CPU.exec (σ := Watch) 0x5D) := by wsim_tac
theorem exec_5e : WSim (CPU.exec (σ := NES) 0x5E) (CPU.exec (σ := Watch) 0x5E) := by wsim_tac
theorem exec_5f : WSim (CPU.exec (σ := NES) 0x5F) (CPU.exec (σ := Watch) 0x5F) := by wsim_tac
theorem exec_60 : WSim (CPU.exec (σ := NES) 0x60) (CPU.exec (σ := Watch) 0x60) := by wsim_tac
theorem exec_61 : WSim (CPU.exec (σ := NES) 0x61) (CPU.exec (σ := Watch) 0x61) := by wsim_tac
theorem exec_62 : WSim (CPU.exec (σ := NES) 0x62) (CPU.exec (σ := Watch) 0x62) := by wsim_tac
theorem exec_63 : WSim (CPU.exec (σ := NES) 0x63) (CPU.exec (σ := Watch) 0x63) := by wsim_tac
theorem exec_64 : WSim (CPU.exec (σ := NES) 0x64) (CPU.exec (σ := Watch) 0x64) := by wsim_tac
theorem exec_65 : WSim (CPU.exec (σ := NES) 0x65) (CPU.exec (σ := Watch) 0x65) := by wsim_tac
theorem exec_66 : WSim (CPU.exec (σ := NES) 0x66) (CPU.exec (σ := Watch) 0x66) := by wsim_tac
theorem exec_67 : WSim (CPU.exec (σ := NES) 0x67) (CPU.exec (σ := Watch) 0x67) := by wsim_tac
theorem exec_68 : WSim (CPU.exec (σ := NES) 0x68) (CPU.exec (σ := Watch) 0x68) := by wsim_tac
theorem exec_69 : WSim (CPU.exec (σ := NES) 0x69) (CPU.exec (σ := Watch) 0x69) := by wsim_tac
theorem exec_6a : WSim (CPU.exec (σ := NES) 0x6A) (CPU.exec (σ := Watch) 0x6A) := by wsim_tac
theorem exec_6b : WSim (CPU.exec (σ := NES) 0x6B) (CPU.exec (σ := Watch) 0x6B) := by wsim_tac
theorem exec_6c : WSim (CPU.exec (σ := NES) 0x6C) (CPU.exec (σ := Watch) 0x6C) := by wsim_tac
theorem exec_6d : WSim (CPU.exec (σ := NES) 0x6D) (CPU.exec (σ := Watch) 0x6D) := by wsim_tac
theorem exec_6e : WSim (CPU.exec (σ := NES) 0x6E) (CPU.exec (σ := Watch) 0x6E) := by wsim_tac
theorem exec_6f : WSim (CPU.exec (σ := NES) 0x6F) (CPU.exec (σ := Watch) 0x6F) := by wsim_tac
theorem exec_70 : WSim (CPU.exec (σ := NES) 0x70) (CPU.exec (σ := Watch) 0x70) := by wsim_tac
theorem exec_71 : WSim (CPU.exec (σ := NES) 0x71) (CPU.exec (σ := Watch) 0x71) := by wsim_tac
theorem exec_72 : WSim (CPU.exec (σ := NES) 0x72) (CPU.exec (σ := Watch) 0x72) := by wsim_tac
theorem exec_73 : WSim (CPU.exec (σ := NES) 0x73) (CPU.exec (σ := Watch) 0x73) := by wsim_tac
theorem exec_74 : WSim (CPU.exec (σ := NES) 0x74) (CPU.exec (σ := Watch) 0x74) := by wsim_tac
theorem exec_75 : WSim (CPU.exec (σ := NES) 0x75) (CPU.exec (σ := Watch) 0x75) := by wsim_tac
theorem exec_76 : WSim (CPU.exec (σ := NES) 0x76) (CPU.exec (σ := Watch) 0x76) := by wsim_tac
theorem exec_77 : WSim (CPU.exec (σ := NES) 0x77) (CPU.exec (σ := Watch) 0x77) := by wsim_tac
theorem exec_78 : WSim (CPU.exec (σ := NES) 0x78) (CPU.exec (σ := Watch) 0x78) := by wsim_tac
theorem exec_79 : WSim (CPU.exec (σ := NES) 0x79) (CPU.exec (σ := Watch) 0x79) := by wsim_tac
theorem exec_7a : WSim (CPU.exec (σ := NES) 0x7A) (CPU.exec (σ := Watch) 0x7A) := by wsim_tac
theorem exec_7b : WSim (CPU.exec (σ := NES) 0x7B) (CPU.exec (σ := Watch) 0x7B) := by wsim_tac
theorem exec_7c : WSim (CPU.exec (σ := NES) 0x7C) (CPU.exec (σ := Watch) 0x7C) := by wsim_tac
theorem exec_7d : WSim (CPU.exec (σ := NES) 0x7D) (CPU.exec (σ := Watch) 0x7D) := by wsim_tac
theorem exec_7e : WSim (CPU.exec (σ := NES) 0x7E) (CPU.exec (σ := Watch) 0x7E) := by wsim_tac
theorem exec_7f : WSim (CPU.exec (σ := NES) 0x7F) (CPU.exec (σ := Watch) 0x7F) := by wsim_tac

end Smb.Boot.WatchSim.WSim
