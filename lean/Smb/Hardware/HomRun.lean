import Smb.Hardware.HomExec0
import Smb.Hardware.HomExec1
import Smb.Hardware.HomExec2
import Smb.Hardware.HomExec3

/-! A bus homomorphism commutes with every instruction. -/
namespace Smb.Hardware.Hom
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
variable {σ τ : Type} [Bus σ] [Bus τ] {π : σ → τ}

theorem exec (h : IsHom π) (op : UInt8) : Comm π (CPU.exec (σ := σ) op) (CPU.exec (σ := τ) op) := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := op
  match n, hn with
  | 0, _ => exact exec_00 h
  | 1, _ => exact exec_01 h
  | 2, _ => exact exec_02 h
  | 3, _ => exact exec_03 h
  | 4, _ => exact exec_04 h
  | 5, _ => exact exec_05 h
  | 6, _ => exact exec_06 h
  | 7, _ => exact exec_07 h
  | 8, _ => exact exec_08 h
  | 9, _ => exact exec_09 h
  | 10, _ => exact exec_0a h
  | 11, _ => exact exec_0b h
  | 12, _ => exact exec_0c h
  | 13, _ => exact exec_0d h
  | 14, _ => exact exec_0e h
  | 15, _ => exact exec_0f h
  | 16, _ => exact exec_10 h
  | 17, _ => exact exec_11 h
  | 18, _ => exact exec_12 h
  | 19, _ => exact exec_13 h
  | 20, _ => exact exec_14 h
  | 21, _ => exact exec_15 h
  | 22, _ => exact exec_16 h
  | 23, _ => exact exec_17 h
  | 24, _ => exact exec_18 h
  | 25, _ => exact exec_19 h
  | 26, _ => exact exec_1a h
  | 27, _ => exact exec_1b h
  | 28, _ => exact exec_1c h
  | 29, _ => exact exec_1d h
  | 30, _ => exact exec_1e h
  | 31, _ => exact exec_1f h
  | 32, _ => exact exec_20 h
  | 33, _ => exact exec_21 h
  | 34, _ => exact exec_22 h
  | 35, _ => exact exec_23 h
  | 36, _ => exact exec_24 h
  | 37, _ => exact exec_25 h
  | 38, _ => exact exec_26 h
  | 39, _ => exact exec_27 h
  | 40, _ => exact exec_28 h
  | 41, _ => exact exec_29 h
  | 42, _ => exact exec_2a h
  | 43, _ => exact exec_2b h
  | 44, _ => exact exec_2c h
  | 45, _ => exact exec_2d h
  | 46, _ => exact exec_2e h
  | 47, _ => exact exec_2f h
  | 48, _ => exact exec_30 h
  | 49, _ => exact exec_31 h
  | 50, _ => exact exec_32 h
  | 51, _ => exact exec_33 h
  | 52, _ => exact exec_34 h
  | 53, _ => exact exec_35 h
  | 54, _ => exact exec_36 h
  | 55, _ => exact exec_37 h
  | 56, _ => exact exec_38 h
  | 57, _ => exact exec_39 h
  | 58, _ => exact exec_3a h
  | 59, _ => exact exec_3b h
  | 60, _ => exact exec_3c h
  | 61, _ => exact exec_3d h
  | 62, _ => exact exec_3e h
  | 63, _ => exact exec_3f h
  | 64, _ => exact exec_40 h
  | 65, _ => exact exec_41 h
  | 66, _ => exact exec_42 h
  | 67, _ => exact exec_43 h
  | 68, _ => exact exec_44 h
  | 69, _ => exact exec_45 h
  | 70, _ => exact exec_46 h
  | 71, _ => exact exec_47 h
  | 72, _ => exact exec_48 h
  | 73, _ => exact exec_49 h
  | 74, _ => exact exec_4a h
  | 75, _ => exact exec_4b h
  | 76, _ => exact exec_4c h
  | 77, _ => exact exec_4d h
  | 78, _ => exact exec_4e h
  | 79, _ => exact exec_4f h
  | 80, _ => exact exec_50 h
  | 81, _ => exact exec_51 h
  | 82, _ => exact exec_52 h
  | 83, _ => exact exec_53 h
  | 84, _ => exact exec_54 h
  | 85, _ => exact exec_55 h
  | 86, _ => exact exec_56 h
  | 87, _ => exact exec_57 h
  | 88, _ => exact exec_58 h
  | 89, _ => exact exec_59 h
  | 90, _ => exact exec_5a h
  | 91, _ => exact exec_5b h
  | 92, _ => exact exec_5c h
  | 93, _ => exact exec_5d h
  | 94, _ => exact exec_5e h
  | 95, _ => exact exec_5f h
  | 96, _ => exact exec_60 h
  | 97, _ => exact exec_61 h
  | 98, _ => exact exec_62 h
  | 99, _ => exact exec_63 h
  | 100, _ => exact exec_64 h
  | 101, _ => exact exec_65 h
  | 102, _ => exact exec_66 h
  | 103, _ => exact exec_67 h
  | 104, _ => exact exec_68 h
  | 105, _ => exact exec_69 h
  | 106, _ => exact exec_6a h
  | 107, _ => exact exec_6b h
  | 108, _ => exact exec_6c h
  | 109, _ => exact exec_6d h
  | 110, _ => exact exec_6e h
  | 111, _ => exact exec_6f h
  | 112, _ => exact exec_70 h
  | 113, _ => exact exec_71 h
  | 114, _ => exact exec_72 h
  | 115, _ => exact exec_73 h
  | 116, _ => exact exec_74 h
  | 117, _ => exact exec_75 h
  | 118, _ => exact exec_76 h
  | 119, _ => exact exec_77 h
  | 120, _ => exact exec_78 h
  | 121, _ => exact exec_79 h
  | 122, _ => exact exec_7a h
  | 123, _ => exact exec_7b h
  | 124, _ => exact exec_7c h
  | 125, _ => exact exec_7d h
  | 126, _ => exact exec_7e h
  | 127, _ => exact exec_7f h
  | 128, _ => exact exec_80 h
  | 129, _ => exact exec_81 h
  | 130, _ => exact exec_82 h
  | 131, _ => exact exec_83 h
  | 132, _ => exact exec_84 h
  | 133, _ => exact exec_85 h
  | 134, _ => exact exec_86 h
  | 135, _ => exact exec_87 h
  | 136, _ => exact exec_88 h
  | 137, _ => exact exec_89 h
  | 138, _ => exact exec_8a h
  | 139, _ => exact exec_8b h
  | 140, _ => exact exec_8c h
  | 141, _ => exact exec_8d h
  | 142, _ => exact exec_8e h
  | 143, _ => exact exec_8f h
  | 144, _ => exact exec_90 h
  | 145, _ => exact exec_91 h
  | 146, _ => exact exec_92 h
  | 147, _ => exact exec_93 h
  | 148, _ => exact exec_94 h
  | 149, _ => exact exec_95 h
  | 150, _ => exact exec_96 h
  | 151, _ => exact exec_97 h
  | 152, _ => exact exec_98 h
  | 153, _ => exact exec_99 h
  | 154, _ => exact exec_9a h
  | 155, _ => exact exec_9b h
  | 156, _ => exact exec_9c h
  | 157, _ => exact exec_9d h
  | 158, _ => exact exec_9e h
  | 159, _ => exact exec_9f h
  | 160, _ => exact exec_a0 h
  | 161, _ => exact exec_a1 h
  | 162, _ => exact exec_a2 h
  | 163, _ => exact exec_a3 h
  | 164, _ => exact exec_a4 h
  | 165, _ => exact exec_a5 h
  | 166, _ => exact exec_a6 h
  | 167, _ => exact exec_a7 h
  | 168, _ => exact exec_a8 h
  | 169, _ => exact exec_a9 h
  | 170, _ => exact exec_aa h
  | 171, _ => exact exec_ab h
  | 172, _ => exact exec_ac h
  | 173, _ => exact exec_ad h
  | 174, _ => exact exec_ae h
  | 175, _ => exact exec_af h
  | 176, _ => exact exec_b0 h
  | 177, _ => exact exec_b1 h
  | 178, _ => exact exec_b2 h
  | 179, _ => exact exec_b3 h
  | 180, _ => exact exec_b4 h
  | 181, _ => exact exec_b5 h
  | 182, _ => exact exec_b6 h
  | 183, _ => exact exec_b7 h
  | 184, _ => exact exec_b8 h
  | 185, _ => exact exec_b9 h
  | 186, _ => exact exec_ba h
  | 187, _ => exact exec_bb h
  | 188, _ => exact exec_bc h
  | 189, _ => exact exec_bd h
  | 190, _ => exact exec_be h
  | 191, _ => exact exec_bf h
  | 192, _ => exact exec_c0 h
  | 193, _ => exact exec_c1 h
  | 194, _ => exact exec_c2 h
  | 195, _ => exact exec_c3 h
  | 196, _ => exact exec_c4 h
  | 197, _ => exact exec_c5 h
  | 198, _ => exact exec_c6 h
  | 199, _ => exact exec_c7 h
  | 200, _ => exact exec_c8 h
  | 201, _ => exact exec_c9 h
  | 202, _ => exact exec_ca h
  | 203, _ => exact exec_cb h
  | 204, _ => exact exec_cc h
  | 205, _ => exact exec_cd h
  | 206, _ => exact exec_ce h
  | 207, _ => exact exec_cf h
  | 208, _ => exact exec_d0 h
  | 209, _ => exact exec_d1 h
  | 210, _ => exact exec_d2 h
  | 211, _ => exact exec_d3 h
  | 212, _ => exact exec_d4 h
  | 213, _ => exact exec_d5 h
  | 214, _ => exact exec_d6 h
  | 215, _ => exact exec_d7 h
  | 216, _ => exact exec_d8 h
  | 217, _ => exact exec_d9 h
  | 218, _ => exact exec_da h
  | 219, _ => exact exec_db h
  | 220, _ => exact exec_dc h
  | 221, _ => exact exec_dd h
  | 222, _ => exact exec_de h
  | 223, _ => exact exec_df h
  | 224, _ => exact exec_e0 h
  | 225, _ => exact exec_e1 h
  | 226, _ => exact exec_e2 h
  | 227, _ => exact exec_e3 h
  | 228, _ => exact exec_e4 h
  | 229, _ => exact exec_e5 h
  | 230, _ => exact exec_e6 h
  | 231, _ => exact exec_e7 h
  | 232, _ => exact exec_e8 h
  | 233, _ => exact exec_e9 h
  | 234, _ => exact exec_ea h
  | 235, _ => exact exec_eb h
  | 236, _ => exact exec_ec h
  | 237, _ => exact exec_ed h
  | 238, _ => exact exec_ee h
  | 239, _ => exact exec_ef h
  | 240, _ => exact exec_f0 h
  | 241, _ => exact exec_f1 h
  | 242, _ => exact exec_f2 h
  | 243, _ => exact exec_f3 h
  | 244, _ => exact exec_f4 h
  | 245, _ => exact exec_f5 h
  | 246, _ => exact exec_f6 h
  | 247, _ => exact exec_f7 h
  | 248, _ => exact exec_f8 h
  | 249, _ => exact exec_f9 h
  | 250, _ => exact exec_fa h
  | 251, _ => exact exec_fb h
  | 252, _ => exact exec_fc h
  | 253, _ => exact exec_fd h
  | 254, _ => exact exec_fe h
  | 255, _ => exact exec_ff h
  | n + 256, hn => exact absurd hn (by omega)

theorem stepTail (h : IsHom π) (op : UInt8) :
    Comm π (CPU.stepTail (σ := σ) op) (CPU.stepTail (σ := τ) op) := by
  unfold CPU.stepTail
  refine Comm.bind (exec h op) (fun _ => ?_)
  hom_tac h

theorem step (h : IsHom π) : Comm π (CPU.step (σ := σ)) (CPU.step (σ := τ)) := by
  unfold CPU.step
  refine Comm.bind ?_ (fun op => stepTail h op)
  hom_tac h

theorem nmi (h : IsHom π) : Comm π (CPU.nmi (σ := σ)) (CPU.nmi (σ := τ)) := by
  hom_tac h

/-- One instruction, through `π`. -/
theorem step_run (h : IsHom π) (s : σ) : (CPU.step.run (π s)).2 = π (CPU.step.run s).2 := by
  rw [step h s]

end Smb.Hardware.Hom
