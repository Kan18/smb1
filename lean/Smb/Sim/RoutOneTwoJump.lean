import Smb.Sim.RoutOneTwoFall

/-! The ordinary jump branch on both nested stacks. Uses AirSeg's
jumpSwim_call argument at the new depths, sharing airOutput and air_agree
with the shifted falling path. Swimming remains a separate path. -/
namespace Smb.Sim.Shifted
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play
open RoutOneTwo
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

def jumpDisp (s : UInt8) (r : Ram) : Ram := fun i =>
  bif i == 7 then 0xB3 else bif i == 6 then 0x76 else bif i == 5 then 0xB3 else bif i == 4 then 0x50 else
  bif i == 0xFD + s.toUInt16 then 0x50 else bif i == 0xFE + s.toUInt16 then 0xB3 else
  bif i == 0x789 then 0x18 else r i

theorem jump_dispatch_call (sp : UInt8) (hs : Depth sp) (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xB33E ≤ a && a ≤ 0xB350 || 0x8E04 ≤ a && a ≤ 0x8E18) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x333E dispCode) (hje : CodeAt prg 0x0E04 jumpEngineCode) (hI : (p &&& 4 == 0) = false)
    (h70B : ram 0x70B = 0) (hst : ram 0x1D = 1) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB33E, a, x, y, sp-2, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB376, a', x', y', sp-2, p'⟩, jumpDisp sp ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, dispCode, jumpEngineCode, UInt16.reduceAdd] at hcode hje
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB33E, a, x, y, sp-2, p⟩, ram, prg, cyc, bad⟩).2 = f
  rcases hs with rfl | rfl <;>
    sym_run hrun [hcode, hje, hI, h70B, hst] until 0xB376
  all_goals
    intros
    clear hcode hje
    subst hrun
    call_finish [jumpDisp]

theorem jump_dispatch_ok :
    checked 0xB33E 0xF1 0xB376 (Config.parse (textD1.replace " F5" " F1")) entryD1.cells = true ∧
    checked 0xB33E 0xF3 0xB376 (Config.parse (textD1.replace " F5" " F3")) entryD1.cells = true := by
  native_decide

theorem jump_dispatch {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (st : ShiftStable s stk)
    (hk : FnKeeps I (fun x => x.set 0x789 0x18)) (r : Ram) (hz : r 0x70B = 0) (hg : r 0x1D = 1) :
    Run (ShiftStage I r 0xB33E (s-2) (moveFrame s stk)) [0xB33E,0xB376] 0xB376
      (ShiftStage I (r.set 0x789 0x18) 0xB376 (s-2) (moveFrame s stk)) := by
  refine piece 40 (s := s-2) (u := s-2) (f := jumpDisp s) ?_ ?_
    (shiftPost (move_stable hs st) hk (setc_respM _ _) ?_ ?_)
  · intro c h
    have mem : ∀ d ∈ entryD1.cells, d.2.mem (c.p.ram d.1) = true := by
      have e := (h.agree 0x1D mc).trans hg
      have z := (h.agree 0x70B mc).trans hz
      simp [entryD1, VS.mem,e,z]
    refine ⟨h.here,?_⟩
    rcases hs with rfl | rfl
    · exact ⟨_,_,jump_dispatch_ok.1,mem⟩
    · exact ⟨_,_,jump_dispatch_ok.2,mem⟩
  · intro c h hc hi
    exact jump_dispatch_call s hs 0xB376 (by intro a ha; revert ha; bv_decide) 0 _ _ _ _ _ _ _ _
      (codes_disp hc).1 (codes_disp hc).2 hi ((h.agree 0x70B mc).trans hz) ((h.agree 0x1D mc).trans hg)
  · intro x i hi
    simp only [Junk] at hi
    unfold jumpDisp Ram.set
    rcases hs with rfl | rfl <;> bv_decide
  · intro x i lo hi
    unfold jumpDisp
    rcases hs with rfl | rfl <;> bv_decide

def jumpOutput (s : UInt8) (ram : Ram) : Ram := airOutput s (fun i => bif i == 0x709 && airFall ram then ram 0x70A else ram i)
section
attribute [local irreducible] frictionRam mphRam mphCarry mphHi frictionCycles frictionAbs gravityRam

set_option linter.unusedVariables false

theorem jump_call (s : UInt8) (hs : Depth s) (stop : UInt16) (hstop : ∀ a : UInt16, (0xB376 ≤ a && a ≤ 0xC046) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x3376 jumpSwimCode) (hfcode : CodeAt prg 0x35CC imposeFrictionCode)
    (hhcode : CodeAt prg 0x3F09 movePlayerHorizontallyCode)
    (hvcode : CodeAt prg 0x3F4D movePlayerVerticallyCode) (hgcode : CodeAt prg 0x3FD7 imposeGravityCode)
    (hfrts : prg 0x3623 = 0x60) (hhrts : prg 0x3F4C = 0x60) (hgrts : prg 0x4046 = 0x60)
    (hI : (p &&& 4 == 0) = false) (hswim : ram 0x704 = 0) (hjs : ram 0x70E = 0)
    (hspd : ram 0x9F + 0x40 < 0x80) (hlo : ram (0xFF + s.toUInt16) = 0x2D) (hhi : ram (0x100 + s.toUInt16) = 0xB1) :
    ∃ j a' x' y' p' c' R, ((CPU.runTo (σ := Plain) stop (m + 300)).run ⟨⟨0xB376, a, x, y, s-2, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB12E, a', x', y', s, p'⟩, R, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false ∧ R = jumpOutput s ram := by
  simp only [CodeAt, jumpSwimCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 300)).run ⟨⟨0xB376, a, x, y, s-2, p⟩, ram, prg, cyc, bad⟩).2 = f
  rcases hs with rfl | rfl <;> simp at hlo hhi <;>
    sym_run hrun [hcode, hfrts, hhrts, hgrts, hI, hlo, hhi, mpvRam, frictionRam_frame, mphRam_frame, gravityRam0_frame] until 0xB12E
      calls [imposeFriction_call, movePlayerHorizontally_call, movePlayerVertically_call]
  all_goals
    intros
    clear hcode hfrts hhrts
    subst hrun
    subst_vars
    (try simp only [bne] at *)
    call_fuel
    repeat apply Exists.intro
    refine ⟨?_, ?_, ?_⟩
    · congr 2
      all_goals (try congr 1)
      all_goals first
        | rfl
        | bv_decide (config := { enums := false })
    · bv_decide (config := { enums := false })
    · funext i
      sym_exec [bne, jumpOutput, airOutput, airFall, ogA, gravityRam, mpvRam, mphRam, frictionRam, gravityVel, gravityY, ypos24, yvel16,
        sext16, dummyIdx, yForceIdx, ySpeedIdx, yPosIdx, yHighIdx, mphPos, mphLo, mphHi, mphCarry, pos24, sext, pageIdx,
        posIdx, forceIdx, speedIdx, frictionSpeed, frictionForce, frictionAbs, frictionClamped, frictionRaw, frictionDir]
      fun_congr
      bv_decide (config := { enums := false })
end

theorem jump_agree {s : UInt8} (hs : Depth s) (ram : Ram) : Agree Junk (jumpOutput s ram) (jumpSwimApply ram) := by
  refine air_agree hs fun i _ => ?_
  unfold jsPreApply
  by_cases hf : airFall ram = true
  · simp only [hf, Bool.and_true, ite_true, Ram.set]
    by_cases e : i = 0x709
    · subst e; simp
    · simp [e]
  · have hf' : airFall ram = false := by simpa using hf
    simp [hf']

theorem jump_above {s : UInt8} (hs : Depth s) (r : Ram) : Above s r (jumpOutput s r) := by
  intro i lo hi
  have hg : (i == 0x416 || i == 0xCE || i == 0xB5 || i == 0x433 || i == 0x9F || i == 7 ||
      i == (0x100 ||| (s-2).toUInt16) &&& 0x7FF) = false := by
    rcases hs with rfl | rfl <;> revert lo hi <;> bv_decide
  have hm : (i == 0x400 || i == 0x86 || i == 0x6D || i == 0 || i == 1 || i == 2 ||
      i == (0x100 ||| (s-4).toUInt16) &&& 0x7FF) = false := by
    rcases hs with rfl | rfl <;> revert lo hi <;> bv_decide
  have hf : (i == 0x705 || i == 0x57 || i == 0x700) = false := by
    rcases hs with rfl | rfl <;> revert lo hi <;> bv_decide
  have b : (i == 0xFD + s.toUInt16) = false ∧ (i == 0xFE + s.toUInt16) = false ∧
      (i == 0x6FF) = false ∧ (i == 0x709) = false ∧ (i == 0) = false ∧ (i == 2) = false := by
    rcases hs with rfl | rfl <;> revert lo hi <;> bv_decide
  obtain ⟨a,c,d,e,f,g⟩ := b
  unfold jumpOutput airOutput
  simp only [gravityRam0_frame _ _ _ _ hg,mpvRam,a,c,d,e,f,g,Bool.false_and,Bool.cond_false,
    mphRam_frame _ _ _ hm,frictionRam_frame _ _ _ hf,Bool.cond_self]

def jumpCells (l : UInt16) : Cells :=
  [(l,.set [0x2D]),(l+1,.set [0xB1]),(0x70E,.set [0]),(0x9F,spdVS),(0x704,.set [0])]

def jumpCfgAt (sp lo hi : String) : Config.C :=
  Config.parse (((textJS.replace " F5" (" " ++ sp)).replace "1f6" lo).replace "1f7" hi)

theorem jump_tables :
    checked 0xB376 0xF1 0xB12E (jumpCfgAt "F1" "1f2" "1f3") (jumpCells 0x1F2) = true ∧
    checked 0xB376 0xF3 0xB12E (jumpCfgAt "F3" "1f4" "1f5") (jumpCells 0x1F4) = true := by
  native_decide

theorem jump_step {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (st : ShiftStable s stk)
    (hk : FnKeeps I jumpSwimApply) (r : Ram) (hp : preJS r) :
    Run (ShiftStage I r 0xB376 (s-2) (moveFrame s stk)) [0xB376,0xB12E] 0xB12E
      (ShiftStage I (jumpSwimApply r) 0xB12E s stk) := by
  have input : ∀ c, ShiftStage I r 0xB376 (s-2) (moveFrame s stk) c → preJS c.p.ram := by
    intro c h
    unfold preJS; rw [h.agree 0x70E mc,h.agree 0x9F mc,h.agree 0x704 mc]; exact hp
  refine piece 300 (s := s-2) (u := s) (f := jumpOutput s) ?_ ?_ ?_
  · intro c h
    have mem : ∀ d ∈ jumpCells (0xFF + s.toUInt16), d.2.mem (c.p.ram d.1) = true := by
      intro d hd
      simp only [jumpCells,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · simp [VS.mem,h.frm.1]
      · have hi := h.frm.2.1
        rcases hs with rfl | rfl <;> simp at hi <;> simp [VS.mem,hi]
      · simp [VS.mem,(input c h).1]
      · exact spdVS_mem _ (input c h).2.1
      · simp [VS.mem,(input c h).2.2]
    refine ⟨h.here,?_⟩
    rcases hs with rfl | rfl
    · exact ⟨_,_,jump_tables.1,mem⟩
    · exact ⟨_,_,jump_tables.2,mem⟩
  · intro c h hc hi
    have hr := rom_air
    obtain ⟨j,a,x,y,p,cyc,R,eq,hI,hR⟩ := jump_call s hs 0xB12E (by intro a ha; revert ha; bv_decide) 0
      c.p.regs.a c.p.regs.x c.p.regs.y c.p.regs.p c.p.ram c.p.prg c.p.cyc c.p.bad
      (codeAt_rom hc hr.1 (Nat.le_of_ble_eq_true rfl))
      (codeAt_rom hc hr.2.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_mph hc)
      (codeAt_rom hc hr.2.2.2.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2.2.2.2.1 (Nat.le_of_ble_eq_true rfl))
      (codeAt_rom hc hr.2.2.2.2.2.1 (Nat.le_of_ble_eq_true rfl)).1
      (codeAt_rom hc hr.2.2.2.2.2.2.1 (Nat.le_of_ble_eq_true rfl)).1
      (codeAt_rom hc hr.2.2.2.2.2.2.2.1 (Nat.le_of_ble_eq_true rfl)).1 hi (input c h).2.2 (input c h).1 (input c h).2.1 h.frm.1 h.frm.2.1
    subst R
    exact ⟨j,a,x,y,p,cyc,eq,hI⟩
  intro c d h hd eq
  have hag : Agree Junk d.p.ram (jumpSwimApply c.p.ram) := by rw [eq]; exact jump_agree hs _
  refine ⟨hd,(agreeM_of_agree hag).trans (jumpSwim_respM _ _ h.agree),hk _ _ h.inv hag,?_⟩
  rw [eq]; exact st _ _ h.frm.2.2 (jump_above hs _)

theorem jump {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (st : ShiftStable s stk)
    (hphys : FnKeeps I msPreApply) (htimer : FnKeeps I (fun x => x.set 0x789 0x18))
    (hk : FnKeeps I jumpSwimApply) (G : Fns0) (r : Ram) (hn : r 0x1D ≠ 3)
    (hz : msPreApply r 0x70B = 0) (hg : msPreApply r 0x1D = 1)
    (hp : preJS ((msPreApply r).set 0x789 0x18)) : Movement I s stk G.full r := by
  have e : G.full.msPre r = msPreApply r := by
    change (if r 0x1D = 3 then G.msPre r else msPreApply r) = _
    simp only [hn,ite_false]
  have ef : G.full.jumpSwim ((msPreApply r).set 0x789 0x18) = jumpSwimApply ((msPreApply r).set 0x789 0x18) := by
    let x := (msPreApply r).set 0x789 0x18
    change (if x 0x70E = 0 ∧ x 0x9F + 0x40 < 0x80 ∧ x 0x704 = 0 then Smb.Exec.Play.jumpSwimApply x else G.jumpSwim x) = jumpSwimApply x
    change x 0x70E = 0 ∧ x 0x9F + 0x40 < 0x80 ∧ x 0x704 = 0 at hp
    rw [ite_eq_left hp,Smb.Exec.Play.jumpSwimApply_eq]
  have em : movePart G.full (G.full.msPre r) = jumpSwimApply ((msPreApply r).set 0x789 0x18) := by
    rw [e]; simp [movePart,hz,hg,ef]
  unfold Movement
  rw [em]
  exact run_dom (((ms hs st hphys r hn).then (jump_dispatch hs st htimer _ hz hg)).then
    (jump_step hs st hk _ hp)) (by decide)

#print axioms jump
end Smb.Sim.Shifted
