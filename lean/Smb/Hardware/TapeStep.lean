import Smb.Hardware.TapeExec0
import Smb.Hardware.TapeExec1
import Smb.Hardware.TapeExec2
import Smb.Hardware.TapeExec3

/-!
# One instruction, the NMI sequence, and runs of instructions on `Mach Tape`

`stepQ` is `CPU.step` without the final NMI check. On `Mach` the check never fires, so
`CPU.step` is `stepQ` there (`mach_step`); on the NES, `CPU.step` is `stepQ` followed by the NMI
sequence when the poll asks for it (`obs_step_split`).

`run_sim`: as long as the NES takes no NMI and no `BRK` finds one pending, `Mach.run n` on the
tape of the values the NES's reads returned stays related (`TRel`) to `n` NES instructions.

`nmi`: the NMI sequence itself, related without `strict` (it does find the NMI pending).
-/
namespace Smb.Hardware.TapeSim
open Smb Smb.Plan
set_option maxRecDepth 20000

theorem exec (op : UInt8) : TSim true (CPU.exec (σ := Obs) op) (CPU.exec (σ := Mach Tape) op) := by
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
  | n + 256, hn => exact absurd hn (by omega)

/-- An instruction without the final NMI check. -/
def stepQ {σ : Type} [Bus σ] : StateM σ Unit := do
  let op ← CPU.fetch
  CPU.exec op
  if (← CPU.getRegs).p &&& CPU.FI == 0 then CPU.unsupported

theorem stepQ_sim : TSim true (stepQ (σ := Obs)) (stepQ (σ := Mach Tape)) := by
  unfold stepQ
  refine TSim.bind ?_ (fun op => TSim.bind (exec op) (fun _ => ?_))
  · tsim_tac
  · exact TSim.bind TSim.getRegs (fun _ => TSim.ite (fun _ => TSim.unsupported) (fun _ => TSim.pure _))

theorem nmi : TSim false (CPU.nmi (σ := Obs)) (CPU.nmi (σ := Mach Tape)) := by tsim_tac

theorem mach_step {δ : Type} [Device δ] (t : Mach δ) : (CPU.step.run t).2 = (stepQ.run t).2 := rfl

theorem tail_run (x : Obs) :
    ((if (CPU.nmiPolled.run x).1 = true then CPU.nmi else pure ()).run (CPU.nmiPolled.run x).2).2 =
      if Bus.nmiPolled x = true then (CPU.nmi.run x).2 else x := by
  have e : CPU.nmiPolled.run x = (Bus.nmiPolled x, x) := rfl
  rw [e]
  dsimp only
  generalize Bus.nmiPolled x = d
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte]

theorem obs_step_split (o : Obs) : (CPU.step.run o).2 =
    if Bus.nmiPolled (stepQ.run o).2 then (CPU.nmi.run (stepQ.run o).2).2 else (stepQ.run o).2 := by
  show (CPU.step.run o).2 = _
  unfold CPU.step CPU.stepTail stepQ
  simp only [TSim.run_bind]
  split
  all_goals
    simp only [TSim.run_bind, tail_run]
    try rfl

/-- `n` NES instructions, observed. -/
def obsRun : Nat → Obs → Obs
  | 0, o => o
  | n + 1, o => obsRun n (CPU.step.run o).2

theorem step_hij (o : Obs) (h : o.hij = true) : (CPU.step.run o).2.hij = true := by
  rw [obs_step_split]
  have h1 := stepQ_sim.2.1 o h
  split
  · exact nmi.2.1 _ h1
  · exact h1

theorem step_log (o : Obs) : ∃ l, (CPU.step.run o).2.log = o.log ++ l := by
  rw [obs_step_split]
  obtain ⟨l₁, h₁⟩ := stepQ_sim.1 o
  split
  · obtain ⟨l₂, h₂⟩ := nmi.1 (stepQ.run o).2
    exact ⟨l₁ ++ l₂, by rw [h₂, h₁, List.append_assoc]⟩
  · exact ⟨l₁, h₁⟩

theorem obsRun_hij (n : Nat) (o : Obs) (h : o.hij = true) : (obsRun n o).hij = true := by
  induction n generalizing o with
  | zero => exact h
  | succ n ih => exact ih _ (step_hij o h)

theorem obsRun_log (n : Nat) (o : Obs) : ∃ l, (obsRun n o).log = o.log ++ l := by
  induction n generalizing o with
  | zero => exact ⟨[], by simp [obsRun]⟩
  | succ n ih =>
    obtain ⟨l₁, h₁⟩ := step_log o
    obtain ⟨l₂, h₂⟩ := ih (CPU.step.run o).2
    exact ⟨l₁ ++ l₂, by show (obsRun n _).log = _; rw [h₂, h₁, List.append_assoc]⟩

/-- **`Mach Tape` follows the NES.** If none of the `n` instructions takes an NMI and no `BRK`
among them finds one pending, then `Mach.run n` on the tape of what the NES's reads returned is
related to the NES after them, and has used exactly that tape. -/
theorem run_sim (n : Nat) : ∀ (o : Obs) (t : Mach Tape) (l suf : List UInt8), TRel o t →
    (∀ j, j < n → Bus.nmiPolled (stepQ.run (obsRun j o)).2 = false) →
    (obsRun n o).hij = false →
    (obsRun n o).log = o.log ++ l → t.dev.bytes = l ++ suf →
    TRel (obsRun n o) (Mach.run n t) ∧ (Mach.run n t).dev.bytes = suf := by
  induction n with
  | zero =>
    intro o t l suf hr _ _ hl ht
    have : l = [] := by simpa [obsRun] using hl
    subst this
    exact ⟨hr, by show t.dev.bytes = suf; simpa using ht⟩
  | succ n ih =>
    intro o t l suf hr hp hh hl ht
    have e : (CPU.step.run o).2 = (stepQ.run o).2 := by
      rw [obs_step_split, show Bus.nmiPolled (stepQ.run o).2 = false from hp 0 (Nat.zero_lt_succ n)]; rfl
    obtain ⟨l₁, h₁⟩ := stepQ_sim.1 o
    obtain ⟨l₂, h₂⟩ := obsRun_log n (stepQ.run o).2
    have hl' : (obsRun n (CPU.step.run o).2).log = o.log ++ l := hl
    rw [e] at hl'
    rw [h₂, h₁, List.append_assoc] at hl'
    have hl2 : l = l₁ ++ l₂ := (List.append_cancel_left hl').symm
    subst hl2
    have hh' : (obsRun n (CPU.step.run o).2).hij = false := hh
    rw [e] at hh'
    have hq : (stepQ.run o).2.hij = false := by
      cases e2 : (stepQ.run o).2.hij
      · rfl
      · rw [obsRun_hij n _ e2] at hh'; cases hh'
    obtain ⟨_, hr1, ht1, _⟩ := stepQ_sim.2.2 o t l₁ (l₂ ++ suf) hr (fun _ => hq) h₁
      (by rw [ht, List.append_assoc])
    have := ih (stepQ.run o).2 (stepQ.run t).2 l₂ suf hr1
      (fun j hj => by
        have := hp (j + 1) (Nat.succ_lt_succ hj)
        show Bus.nmiPolled (stepQ.run (obsRun j (stepQ.run o).2)).2 = false
        rw [← e]; exact this)
      hh' h₂ ht1
    show TRel (obsRun n (CPU.step.run o).2) (Mach.run n (CPU.step.run t).2) ∧ _
    rw [e, mach_step]
    exact this

end Smb.Hardware.TapeSim
