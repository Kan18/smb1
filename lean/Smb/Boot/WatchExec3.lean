import Smb.Boot.Watch

/-! Every opcode on the NES is followed by the same opcode under `Watch` (generated). -/
namespace Smb.Boot.WatchSim.WSim
open Smb Smb.Plan

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem exec_c0 : WSim (CPU.exec (σ := NES) 0xC0) (CPU.exec (σ := Watch) 0xC0) := by wsim_tac
theorem exec_c1 : WSim (CPU.exec (σ := NES) 0xC1) (CPU.exec (σ := Watch) 0xC1) := by wsim_tac
theorem exec_c2 : WSim (CPU.exec (σ := NES) 0xC2) (CPU.exec (σ := Watch) 0xC2) := by wsim_tac
theorem exec_c3 : WSim (CPU.exec (σ := NES) 0xC3) (CPU.exec (σ := Watch) 0xC3) := by wsim_tac
theorem exec_c4 : WSim (CPU.exec (σ := NES) 0xC4) (CPU.exec (σ := Watch) 0xC4) := by wsim_tac
theorem exec_c5 : WSim (CPU.exec (σ := NES) 0xC5) (CPU.exec (σ := Watch) 0xC5) := by wsim_tac
theorem exec_c6 : WSim (CPU.exec (σ := NES) 0xC6) (CPU.exec (σ := Watch) 0xC6) := by wsim_tac
theorem exec_c7 : WSim (CPU.exec (σ := NES) 0xC7) (CPU.exec (σ := Watch) 0xC7) := by wsim_tac
theorem exec_c8 : WSim (CPU.exec (σ := NES) 0xC8) (CPU.exec (σ := Watch) 0xC8) := by wsim_tac
theorem exec_c9 : WSim (CPU.exec (σ := NES) 0xC9) (CPU.exec (σ := Watch) 0xC9) := by wsim_tac
theorem exec_ca : WSim (CPU.exec (σ := NES) 0xCA) (CPU.exec (σ := Watch) 0xCA) := by wsim_tac
theorem exec_cb : WSim (CPU.exec (σ := NES) 0xCB) (CPU.exec (σ := Watch) 0xCB) := by wsim_tac
theorem exec_cc : WSim (CPU.exec (σ := NES) 0xCC) (CPU.exec (σ := Watch) 0xCC) := by wsim_tac
theorem exec_cd : WSim (CPU.exec (σ := NES) 0xCD) (CPU.exec (σ := Watch) 0xCD) := by wsim_tac
theorem exec_ce : WSim (CPU.exec (σ := NES) 0xCE) (CPU.exec (σ := Watch) 0xCE) := by wsim_tac
theorem exec_cf : WSim (CPU.exec (σ := NES) 0xCF) (CPU.exec (σ := Watch) 0xCF) := by wsim_tac
theorem exec_d0 : WSim (CPU.exec (σ := NES) 0xD0) (CPU.exec (σ := Watch) 0xD0) := by wsim_tac
theorem exec_d1 : WSim (CPU.exec (σ := NES) 0xD1) (CPU.exec (σ := Watch) 0xD1) := by wsim_tac
theorem exec_d2 : WSim (CPU.exec (σ := NES) 0xD2) (CPU.exec (σ := Watch) 0xD2) := by wsim_tac
theorem exec_d3 : WSim (CPU.exec (σ := NES) 0xD3) (CPU.exec (σ := Watch) 0xD3) := by wsim_tac
theorem exec_d4 : WSim (CPU.exec (σ := NES) 0xD4) (CPU.exec (σ := Watch) 0xD4) := by wsim_tac
theorem exec_d5 : WSim (CPU.exec (σ := NES) 0xD5) (CPU.exec (σ := Watch) 0xD5) := by wsim_tac
theorem exec_d6 : WSim (CPU.exec (σ := NES) 0xD6) (CPU.exec (σ := Watch) 0xD6) := by wsim_tac
theorem exec_d7 : WSim (CPU.exec (σ := NES) 0xD7) (CPU.exec (σ := Watch) 0xD7) := by wsim_tac
theorem exec_d8 : WSim (CPU.exec (σ := NES) 0xD8) (CPU.exec (σ := Watch) 0xD8) := by wsim_tac
theorem exec_d9 : WSim (CPU.exec (σ := NES) 0xD9) (CPU.exec (σ := Watch) 0xD9) := by wsim_tac
theorem exec_da : WSim (CPU.exec (σ := NES) 0xDA) (CPU.exec (σ := Watch) 0xDA) := by wsim_tac
theorem exec_db : WSim (CPU.exec (σ := NES) 0xDB) (CPU.exec (σ := Watch) 0xDB) := by wsim_tac
theorem exec_dc : WSim (CPU.exec (σ := NES) 0xDC) (CPU.exec (σ := Watch) 0xDC) := by wsim_tac
theorem exec_dd : WSim (CPU.exec (σ := NES) 0xDD) (CPU.exec (σ := Watch) 0xDD) := by wsim_tac
theorem exec_de : WSim (CPU.exec (σ := NES) 0xDE) (CPU.exec (σ := Watch) 0xDE) := by wsim_tac
theorem exec_df : WSim (CPU.exec (σ := NES) 0xDF) (CPU.exec (σ := Watch) 0xDF) := by wsim_tac
theorem exec_e0 : WSim (CPU.exec (σ := NES) 0xE0) (CPU.exec (σ := Watch) 0xE0) := by wsim_tac
theorem exec_e1 : WSim (CPU.exec (σ := NES) 0xE1) (CPU.exec (σ := Watch) 0xE1) := by wsim_tac
theorem exec_e2 : WSim (CPU.exec (σ := NES) 0xE2) (CPU.exec (σ := Watch) 0xE2) := by wsim_tac
theorem exec_e3 : WSim (CPU.exec (σ := NES) 0xE3) (CPU.exec (σ := Watch) 0xE3) := by wsim_tac
theorem exec_e4 : WSim (CPU.exec (σ := NES) 0xE4) (CPU.exec (σ := Watch) 0xE4) := by wsim_tac
theorem exec_e5 : WSim (CPU.exec (σ := NES) 0xE5) (CPU.exec (σ := Watch) 0xE5) := by wsim_tac
theorem exec_e6 : WSim (CPU.exec (σ := NES) 0xE6) (CPU.exec (σ := Watch) 0xE6) := by wsim_tac
theorem exec_e7 : WSim (CPU.exec (σ := NES) 0xE7) (CPU.exec (σ := Watch) 0xE7) := by wsim_tac
theorem exec_e8 : WSim (CPU.exec (σ := NES) 0xE8) (CPU.exec (σ := Watch) 0xE8) := by wsim_tac
theorem exec_e9 : WSim (CPU.exec (σ := NES) 0xE9) (CPU.exec (σ := Watch) 0xE9) := by wsim_tac
theorem exec_ea : WSim (CPU.exec (σ := NES) 0xEA) (CPU.exec (σ := Watch) 0xEA) := by wsim_tac
theorem exec_eb : WSim (CPU.exec (σ := NES) 0xEB) (CPU.exec (σ := Watch) 0xEB) := by wsim_tac
theorem exec_ec : WSim (CPU.exec (σ := NES) 0xEC) (CPU.exec (σ := Watch) 0xEC) := by wsim_tac
theorem exec_ed : WSim (CPU.exec (σ := NES) 0xED) (CPU.exec (σ := Watch) 0xED) := by wsim_tac
theorem exec_ee : WSim (CPU.exec (σ := NES) 0xEE) (CPU.exec (σ := Watch) 0xEE) := by wsim_tac
theorem exec_ef : WSim (CPU.exec (σ := NES) 0xEF) (CPU.exec (σ := Watch) 0xEF) := by wsim_tac
theorem exec_f0 : WSim (CPU.exec (σ := NES) 0xF0) (CPU.exec (σ := Watch) 0xF0) := by wsim_tac
theorem exec_f1 : WSim (CPU.exec (σ := NES) 0xF1) (CPU.exec (σ := Watch) 0xF1) := by wsim_tac
theorem exec_f2 : WSim (CPU.exec (σ := NES) 0xF2) (CPU.exec (σ := Watch) 0xF2) := by wsim_tac
theorem exec_f3 : WSim (CPU.exec (σ := NES) 0xF3) (CPU.exec (σ := Watch) 0xF3) := by wsim_tac
theorem exec_f4 : WSim (CPU.exec (σ := NES) 0xF4) (CPU.exec (σ := Watch) 0xF4) := by wsim_tac
theorem exec_f5 : WSim (CPU.exec (σ := NES) 0xF5) (CPU.exec (σ := Watch) 0xF5) := by wsim_tac
theorem exec_f6 : WSim (CPU.exec (σ := NES) 0xF6) (CPU.exec (σ := Watch) 0xF6) := by wsim_tac
theorem exec_f7 : WSim (CPU.exec (σ := NES) 0xF7) (CPU.exec (σ := Watch) 0xF7) := by wsim_tac
theorem exec_f8 : WSim (CPU.exec (σ := NES) 0xF8) (CPU.exec (σ := Watch) 0xF8) := by wsim_tac
theorem exec_f9 : WSim (CPU.exec (σ := NES) 0xF9) (CPU.exec (σ := Watch) 0xF9) := by wsim_tac
theorem exec_fa : WSim (CPU.exec (σ := NES) 0xFA) (CPU.exec (σ := Watch) 0xFA) := by wsim_tac
theorem exec_fb : WSim (CPU.exec (σ := NES) 0xFB) (CPU.exec (σ := Watch) 0xFB) := by wsim_tac
theorem exec_fc : WSim (CPU.exec (σ := NES) 0xFC) (CPU.exec (σ := Watch) 0xFC) := by wsim_tac
theorem exec_fd : WSim (CPU.exec (σ := NES) 0xFD) (CPU.exec (σ := Watch) 0xFD) := by wsim_tac
theorem exec_fe : WSim (CPU.exec (σ := NES) 0xFE) (CPU.exec (σ := Watch) 0xFE) := by wsim_tac
theorem exec_ff : WSim (CPU.exec (σ := NES) 0xFF) (CPU.exec (σ := Watch) 0xFF) := by wsim_tac

end Smb.Boot.WatchSim.WSim
