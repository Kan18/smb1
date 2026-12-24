import Smb.Sim.RoutOneTwoJoin

/-! Shift the call sites of MsPreSeg, Dispatch and RetSegs. The old
physics_call is already stack-parametric and is used unchanged. -/
namespace Smb.Sim.Shifted
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play
open RoutOneTwo
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

def moveFrame (s : UInt8) (stk : Ram → Prop) (r : Ram) : Prop :=
  r (0xFF + s.toUInt16) = 0x2D ∧ r (0x100 + s.toUInt16) = 0xB1 ∧ stk r

theorem move_stable {s : UInt8} {stk : Ram → Prop} (hs : Depth s) (st : ShiftStable s stk) :
    ShiftStable (s-2) (moveFrame s stk) := by
  intro x y h a
  refine ⟨(a _ ?_ ?_).trans h.1,(a _ ?_ ?_).trans h.2.1,st _ _ h.2.2 ?_⟩
  all_goals try (rcases hs with rfl | rfl <;> decide)
  intro i lo hi
  exact a i (by rcases hs with rfl | rfl <;> revert lo <;> bv_decide) hi

def msPush (s : UInt8) (ram : Ram) : Ram := fun i =>
  bif i == 0xFD + s.toUInt16 then 0x3D else bif i == 0xFE + s.toUInt16 then 0xB3 else
  bif i == 0xFF + s.toUInt16 then 0x2D else bif i == 0x100 + s.toUInt16 then 0xB1 else crouchApply ram i

attribute [local irreducible] physicsRam

theorem ms_call (sp : UInt8) (hs : Depth sp) (stop : UInt16)
    (hstop : ∀ a : UInt16, (a == 0xB12B || (0xB329 ≤ a && a ≤ 0xB33D) || (0xB450 ≤ a && a ≤ 0xB58B)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hj : CodeAt prg 0x312B jsrMs) (hc : CodeAt prg 0x3329 crouchCode) (hrts : prg 0x358B = 0x60)
    (hcode : CodeAt prg 0x3424 physicsCode) (hjcode : CodeAt prg 0x3424 jumpStartCode)
    (hI : (p &&& 4 == 0) = false) (hst : ram 0x1D ≠ 3) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 200)).run ⟨⟨0xB12B, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB33E, a', x', y', sp-2, p'⟩, physicsRam (msPush sp ram), prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, jsrMs, crouchCode, UInt16.reduceAdd] at hj hc
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 200)).run ⟨⟨0xB12B, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = f
  rcases hs with rfl | rfl <;>
    sym_run hrun [hj, hc, hrts, hI, hst, physicsRam_frame] until 0xB33E calls [physics_call]
  all_goals
    intros
    clear hj hc
    subst hrun
    subst_vars
    (try simp only [bne] at *)
    call_fuel
    repeat apply Exists.intro
    apply And.intro
    · congr 2
      all_goals (try congr 1)
      all_goals first
        | rfl
        | (congr 1; funext i; (try sym_exec [bne, msPush, crouchApply]); fun_congr; bv_decide (config := { enums := false }))
    · bv_decide (config := { enums := false })

theorem ms_ok :
    checked 0xB12B 0xF3 0xB33E (Config.parse (textMS.replace " F7" " F3")) [(0x1D,notClimb)] = true ∧
    checked 0xB12B 0xF5 0xB33E (Config.parse (textMS.replace " F7" " F5")) [(0x1D,notClimb)] = true := by
  native_decide

theorem ms {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (st : ShiftStable s stk)
    (hk : FnKeeps I msPreApply) (r : Ram) (hn : r 0x1D ≠ 3) :
    Run (ShiftStage I r 0xB12B s stk) [0xB12B,0xB33E] 0xB33E
      (ShiftStage I (msPreApply r) 0xB33E (s-2) (moveFrame s stk)) := by
  have state : ∀ c, ShiftStage I r 0xB12B s stk c → c.p.ram 0x1D ≠ 3 := by
    intro c h; rw [h.agree 0x1D mc]; exact hn
  refine piece 200 (s := s) (u := s-2) (f := fun x => physicsRam (msPush s x)) ?_ ?_ ?_
  · intro c h
    have mem : ∀ d ∈ ([(0x1D,notClimb)] : Cells), d.2.mem (c.p.ram d.1) = true := by
      intro d hd; simp only [List.mem_singleton] at hd; subst d; exact notClimb_mem _ (state c h)
    refine ⟨h.here,?_⟩
    rcases hs with rfl | rfl
    · exact ⟨_,_,ms_ok.1,mem⟩
    · exact ⟨_,_,ms_ok.2,mem⟩
  · intro c h hc hi
    have hr := rom_ms
    exact ms_call s hs 0xB33E (by intro a ha; revert ha; bv_decide) 0 _ _ _ _ _ _ _ _
      (codeAt_rom hc hr.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2.1 (Nat.le_of_ble_eq_true rfl))
      (codeAt_rom hc hr.2.2.1 (Nat.le_of_ble_eq_true rfl)).1 (codeAt_rom hc hr.2.2.2.1 (Nat.le_of_ble_eq_true rfl))
      (codeAt_rom hc hr.2.2.2.2 (Nat.le_of_ble_eq_true rfl)) hi (state c h)
  intro c d h hd eq
  have hag : Agree Junk d.p.ram (msPreApply c.p.ram) := by
    rw [eq]
    refine (physics_agree (msPush s c.p.ram)).trans ((Respects.comp jumpApply_respects xPhysApply_respects) (msPush s c.p.ram) (crouchApply c.p.ram) ?_)
    intro i hi
    simp only [Junk] at hi
    unfold msPush
    rcases hs with rfl | rfl <;> bv_decide
  refine ⟨hd,(agreeM_of_agree hag).trans (msPre_respM _ _ h.agree),hk _ _ h.inv hag,?_⟩
  rw [eq]
  refine ⟨?_,?_,st _ _ h.frm ?_⟩
  · rcases hs with rfl | rfl <;> rw [physicsRam_frame _ _ (by decide)] <;> rfl
  · rcases hs with rfl | rfl <;> rw [physicsRam_frame _ _ (by decide)] <;> rfl
  · intro i lo hi
    rw [physicsRam_frame _ _ (by rcases hs with rfl | rfl <;> revert lo hi <;> bv_decide)]
    unfold msPush crouchApply
    rcases hs with rfl | rfl <;> bv_decide

def groundDisp (s : UInt8) (r : Ram) : Ram := fun i =>
  bif i == 7 then 0xB3 else bif i == 6 then 0x5A else bif i == 5 then 0xB3 else bif i == 4 then 0x50 else
  bif i == 0xFD + s.toUInt16 then 0x50 else bif i == 0xFE + s.toUInt16 then 0xB3 else
  bif i == 0x789 then 0x18 else r i

theorem disp_call (sp : UInt8) (hs : Depth sp) (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xB33E ≤ a && a ≤ 0xB350 || 0x8E04 ≤ a && a ≤ 0x8E18) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x333E dispCode) (hje : CodeAt prg 0x0E04 jumpEngineCode) (hI : (p &&& 4 == 0) = false)
    (h70B : ram 0x70B = 0) (hst : ram 0x1D = 0) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB33E, a, x, y, sp-2, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB35A, a', x', y', sp-2, p'⟩, groundDisp sp ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, dispCode, jumpEngineCode, UInt16.reduceAdd] at hcode hje
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB33E, a, x, y, sp-2, p⟩, ram, prg, cyc, bad⟩).2 = f
  rcases hs with rfl | rfl <;>
    sym_run hrun [hcode, hje, hI, h70B, hst] until 0xB35A
  all_goals
    intros
    clear hcode hje
    subst hrun
    call_finish [groundDisp]

theorem disp_ok :
    checked 0xB33E 0xF1 0xB35A (Config.parse (textD0.replace " F5" " F1")) entryD0.cells = true ∧
    checked 0xB33E 0xF3 0xB35A (Config.parse (textD0.replace " F5" " F3")) entryD0.cells = true := by
  native_decide

theorem dispatch {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (st : ShiftStable s stk)
    (hk : FnKeeps I (fun x => x.set 0x789 0x18)) (r : Ram) (hz : r 0x70B = 0) (hg : r 0x1D = 0) :
    Run (ShiftStage I r 0xB33E (s-2) (moveFrame s stk)) [0xB33E,0xB35A] 0xB35A
      (ShiftStage I (r.set 0x789 0x18) 0xB35A (s-2) (moveFrame s stk)) := by
  refine piece 40 (s := s-2) (u := s-2) (f := groundDisp s) ?_ ?_
    (shiftPost (move_stable hs st) hk (setc_respM _ _) ?_ ?_)
  · intro c h
    have mem : ∀ d ∈ entryD0.cells, d.2.mem (c.p.ram d.1) = true := by
      have e := (h.agree 0x1D mc).trans hg
      have z := (h.agree 0x70B mc).trans hz
      simp [entryD0, VS.mem,e,z]
    refine ⟨h.here,?_⟩
    rcases hs with rfl | rfl
    · exact ⟨_,_,disp_ok.1,mem⟩
    · exact ⟨_,_,disp_ok.2,mem⟩
  · intro c h hc hi
    exact disp_call s hs 0xB35A (by intro a ha; revert ha; bv_decide) 0 _ _ _ _ _ _ _ _
      (codes_disp hc).1 (codes_disp hc).2 hi ((h.agree 0x70B mc).trans hz) ((h.agree 0x1D mc).trans hg)
  · intro x i hi
    simp only [Junk] at hi
    unfold groundDisp Ram.set
    rcases hs with rfl | rfl <;> bv_decide
  · intro x i lo hi
    unfold groundDisp
    rcases hs with rfl | rfl <;> bv_decide
end Smb.Sim.Shifted
