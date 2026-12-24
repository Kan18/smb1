import Smb.Routine.TaintNes

/-! Every opcode's execution on `NES` is followed by its execution on the tainted machine `TN`. -/
namespace Smb.Routine.TaintNes.TSim
open Smb

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem exec_c0 : TSim (CPU.exec (σ := NES) 0xC0) (CPU.exec (σ := TN) 0xC0) := by tsim_tac
theorem exec_c1 : TSim (CPU.exec (σ := NES) 0xC1) (CPU.exec (σ := TN) 0xC1) := by tsim_tac
theorem exec_c2 : TSim (CPU.exec (σ := NES) 0xC2) (CPU.exec (σ := TN) 0xC2) := by tsim_tac
theorem exec_c3 : TSim (CPU.exec (σ := NES) 0xC3) (CPU.exec (σ := TN) 0xC3) := by tsim_tac
theorem exec_c4 : TSim (CPU.exec (σ := NES) 0xC4) (CPU.exec (σ := TN) 0xC4) := by tsim_tac
theorem exec_c5 : TSim (CPU.exec (σ := NES) 0xC5) (CPU.exec (σ := TN) 0xC5) := by tsim_tac
theorem exec_c6 : TSim (CPU.exec (σ := NES) 0xC6) (CPU.exec (σ := TN) 0xC6) := by tsim_tac
theorem exec_c7 : TSim (CPU.exec (σ := NES) 0xC7) (CPU.exec (σ := TN) 0xC7) := by tsim_tac
theorem exec_c8 : TSim (CPU.exec (σ := NES) 0xC8) (CPU.exec (σ := TN) 0xC8) := by tsim_tac
theorem exec_c9 : TSim (CPU.exec (σ := NES) 0xC9) (CPU.exec (σ := TN) 0xC9) := by tsim_tac
theorem exec_ca : TSim (CPU.exec (σ := NES) 0xCA) (CPU.exec (σ := TN) 0xCA) := by tsim_tac
theorem exec_cb : TSim (CPU.exec (σ := NES) 0xCB) (CPU.exec (σ := TN) 0xCB) := by tsim_tac
theorem exec_cc : TSim (CPU.exec (σ := NES) 0xCC) (CPU.exec (σ := TN) 0xCC) := by tsim_tac
theorem exec_cd : TSim (CPU.exec (σ := NES) 0xCD) (CPU.exec (σ := TN) 0xCD) := by tsim_tac
theorem exec_ce : TSim (CPU.exec (σ := NES) 0xCE) (CPU.exec (σ := TN) 0xCE) := by tsim_tac
theorem exec_cf : TSim (CPU.exec (σ := NES) 0xCF) (CPU.exec (σ := TN) 0xCF) := by tsim_tac
theorem exec_d0 : TSim (CPU.exec (σ := NES) 0xD0) (CPU.exec (σ := TN) 0xD0) := by tsim_tac
theorem exec_d1 : TSim (CPU.exec (σ := NES) 0xD1) (CPU.exec (σ := TN) 0xD1) := by tsim_tac
theorem exec_d2 : TSim (CPU.exec (σ := NES) 0xD2) (CPU.exec (σ := TN) 0xD2) := by tsim_tac
theorem exec_d3 : TSim (CPU.exec (σ := NES) 0xD3) (CPU.exec (σ := TN) 0xD3) := by tsim_tac
theorem exec_d4 : TSim (CPU.exec (σ := NES) 0xD4) (CPU.exec (σ := TN) 0xD4) := by tsim_tac
theorem exec_d5 : TSim (CPU.exec (σ := NES) 0xD5) (CPU.exec (σ := TN) 0xD5) := by tsim_tac
theorem exec_d6 : TSim (CPU.exec (σ := NES) 0xD6) (CPU.exec (σ := TN) 0xD6) := by tsim_tac
theorem exec_d7 : TSim (CPU.exec (σ := NES) 0xD7) (CPU.exec (σ := TN) 0xD7) := by tsim_tac
theorem exec_d8 : TSim (CPU.exec (σ := NES) 0xD8) (CPU.exec (σ := TN) 0xD8) := by tsim_tac
theorem exec_d9 : TSim (CPU.exec (σ := NES) 0xD9) (CPU.exec (σ := TN) 0xD9) := by tsim_tac
theorem exec_da : TSim (CPU.exec (σ := NES) 0xDA) (CPU.exec (σ := TN) 0xDA) := by tsim_tac
theorem exec_db : TSim (CPU.exec (σ := NES) 0xDB) (CPU.exec (σ := TN) 0xDB) := by tsim_tac
theorem exec_dc : TSim (CPU.exec (σ := NES) 0xDC) (CPU.exec (σ := TN) 0xDC) := by tsim_tac
theorem exec_dd : TSim (CPU.exec (σ := NES) 0xDD) (CPU.exec (σ := TN) 0xDD) := by tsim_tac
theorem exec_de : TSim (CPU.exec (σ := NES) 0xDE) (CPU.exec (σ := TN) 0xDE) := by tsim_tac
theorem exec_df : TSim (CPU.exec (σ := NES) 0xDF) (CPU.exec (σ := TN) 0xDF) := by tsim_tac
theorem exec_e0 : TSim (CPU.exec (σ := NES) 0xE0) (CPU.exec (σ := TN) 0xE0) := by tsim_tac
theorem exec_e1 : TSim (CPU.exec (σ := NES) 0xE1) (CPU.exec (σ := TN) 0xE1) := by tsim_tac
theorem exec_e2 : TSim (CPU.exec (σ := NES) 0xE2) (CPU.exec (σ := TN) 0xE2) := by tsim_tac
theorem exec_e3 : TSim (CPU.exec (σ := NES) 0xE3) (CPU.exec (σ := TN) 0xE3) := by tsim_tac
theorem exec_e4 : TSim (CPU.exec (σ := NES) 0xE4) (CPU.exec (σ := TN) 0xE4) := by tsim_tac
theorem exec_e5 : TSim (CPU.exec (σ := NES) 0xE5) (CPU.exec (σ := TN) 0xE5) := by tsim_tac
theorem exec_e6 : TSim (CPU.exec (σ := NES) 0xE6) (CPU.exec (σ := TN) 0xE6) := by tsim_tac
theorem exec_e7 : TSim (CPU.exec (σ := NES) 0xE7) (CPU.exec (σ := TN) 0xE7) := by tsim_tac
theorem exec_e8 : TSim (CPU.exec (σ := NES) 0xE8) (CPU.exec (σ := TN) 0xE8) := by tsim_tac
theorem exec_e9 : TSim (CPU.exec (σ := NES) 0xE9) (CPU.exec (σ := TN) 0xE9) := by tsim_tac
theorem exec_ea : TSim (CPU.exec (σ := NES) 0xEA) (CPU.exec (σ := TN) 0xEA) := by tsim_tac
theorem exec_eb : TSim (CPU.exec (σ := NES) 0xEB) (CPU.exec (σ := TN) 0xEB) := by tsim_tac
theorem exec_ec : TSim (CPU.exec (σ := NES) 0xEC) (CPU.exec (σ := TN) 0xEC) := by tsim_tac
theorem exec_ed : TSim (CPU.exec (σ := NES) 0xED) (CPU.exec (σ := TN) 0xED) := by tsim_tac
theorem exec_ee : TSim (CPU.exec (σ := NES) 0xEE) (CPU.exec (σ := TN) 0xEE) := by tsim_tac
theorem exec_ef : TSim (CPU.exec (σ := NES) 0xEF) (CPU.exec (σ := TN) 0xEF) := by tsim_tac
theorem exec_f0 : TSim (CPU.exec (σ := NES) 0xF0) (CPU.exec (σ := TN) 0xF0) := by tsim_tac
theorem exec_f1 : TSim (CPU.exec (σ := NES) 0xF1) (CPU.exec (σ := TN) 0xF1) := by tsim_tac
theorem exec_f2 : TSim (CPU.exec (σ := NES) 0xF2) (CPU.exec (σ := TN) 0xF2) := by tsim_tac
theorem exec_f3 : TSim (CPU.exec (σ := NES) 0xF3) (CPU.exec (σ := TN) 0xF3) := by tsim_tac
theorem exec_f4 : TSim (CPU.exec (σ := NES) 0xF4) (CPU.exec (σ := TN) 0xF4) := by tsim_tac
theorem exec_f5 : TSim (CPU.exec (σ := NES) 0xF5) (CPU.exec (σ := TN) 0xF5) := by tsim_tac
theorem exec_f6 : TSim (CPU.exec (σ := NES) 0xF6) (CPU.exec (σ := TN) 0xF6) := by tsim_tac
theorem exec_f7 : TSim (CPU.exec (σ := NES) 0xF7) (CPU.exec (σ := TN) 0xF7) := by tsim_tac
theorem exec_f8 : TSim (CPU.exec (σ := NES) 0xF8) (CPU.exec (σ := TN) 0xF8) := by tsim_tac
theorem exec_f9 : TSim (CPU.exec (σ := NES) 0xF9) (CPU.exec (σ := TN) 0xF9) := by tsim_tac
theorem exec_fa : TSim (CPU.exec (σ := NES) 0xFA) (CPU.exec (σ := TN) 0xFA) := by tsim_tac
theorem exec_fb : TSim (CPU.exec (σ := NES) 0xFB) (CPU.exec (σ := TN) 0xFB) := by tsim_tac
theorem exec_fc : TSim (CPU.exec (σ := NES) 0xFC) (CPU.exec (σ := TN) 0xFC) := by tsim_tac
theorem exec_fd : TSim (CPU.exec (σ := NES) 0xFD) (CPU.exec (σ := TN) 0xFD) := by tsim_tac
theorem exec_fe : TSim (CPU.exec (σ := NES) 0xFE) (CPU.exec (σ := TN) 0xFE) := by tsim_tac
theorem exec_ff : TSim (CPU.exec (σ := NES) 0xFF) (CPU.exec (σ := TN) 0xFF) := by tsim_tac

end Smb.Routine.TaintNes.TSim
