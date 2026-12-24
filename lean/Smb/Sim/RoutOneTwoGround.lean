import Smb.Sim.RoutOneTwoMove

/-! Stack-parametric adaptation of OnGround.onGround_call and its
agreement proof. Reuses the animation, friction and movement calls and
their RAM bridges. s is the parent controller S. -/
namespace Smb.Sim.Shifted
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play
open RoutOneTwo
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false

def pushG (s lo : UInt8) (r : Ram) : Ram := fun i =>
  bif i == 0xFD + s.toUInt16 then lo else bif i == 0xFE + s.toUInt16 then 179 else r i

def ogEnd (sp : UInt8) (r3 : Ram) : Ram := fun i => bif i == 0x6FF then ogA r3 else mphRam (sp-4) r3 i

/-- RAM at the `rts`, no direction held / a direction held (written out: `sym_exec` does not unfold
`pushG` in argument position). -/
def ogZ (sp : UInt8) (ram : Ram) : Ram := ogEnd sp (fun i => bif i == (0xFD + sp.toUInt16) then 104 else bif i == (0xFE + sp.toUInt16) then 179 else
  frictionRam 0 (fun i => bif i == (0xFD + sp.toUInt16) then 101 else bif i == (0xFE + sp.toUInt16) then 179 else
    animRam (fun i => bif i == (0xFD + sp.toUInt16) then 92 else bif i == (0xFE + sp.toUInt16) then 179 else ram i) i) i)
def ogN (sp : UInt8) (ram : Ram) : Ram := ogEnd sp (fun i => bif i == (0xFD + sp.toUInt16) then 104 else bif i == (0xFE + sp.toUInt16) then 179 else
  frictionRam (ram 0x0C) (fun i => bif i == (0xFD + sp.toUInt16) then 101 else bif i == (0xFE + sp.toUInt16) then 179 else
    bif i == 51 then ram 0x0C else
    animRam (fun i => bif i == (0xFD + sp.toUInt16) then 92 else bif i == (0xFE + sp.toUInt16) then 179 else ram i) i) i)
def ogRam (sp : UInt8) (ram : Ram) (i : UInt16) : UInt8 := bif ram 0x0C == 0 then ogZ sp ram i else ogN sp ram i

section
attribute [local irreducible] animRam frictionRam mphRam mphCarry mphHi animCycles frictionCycles frictionAbs

set_option linter.unusedVariables false

set_option maxHeartbeats 3000000 in
theorem ground_call (sp : UInt8) (hs : Depth sp) (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xB35A ≤ a && a ≤ 0xB36B || 0xB58F ≤ a && a ≤ 0xBF4C) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x335A onGroundCode) (hacode : CodeAt prg 0x358C animSpeedCode)
    (hfcode : CodeAt prg 0x35CC imposeFrictionCode)
    (hhcode : CodeAt prg 0x3F09 movePlayerHorizontallyCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 200)).run ⟨⟨0xB35A, a, x, y, sp-2, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB36C, a', x', y', sp-2, p'⟩, ogRam sp ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, onGroundCode, UInt16.reduceAdd] at hcode
  have hr1 : prg 0x35CB = 0x60 := by
    have h := hacode; simp only [CodeAt, animSpeedCode, UInt16.reduceAdd] at h; simp [h]
  have hr2 : prg 0x3623 = 0x60 := by
    have h := hfcode; simp only [CodeAt, imposeFrictionCode, UInt16.reduceAdd] at h; simp [h]
  have hr3 : prg 0x3F4C = 0x60 := by
    have h := hhcode; simp only [CodeAt, movePlayerHorizontallyCode, moveObjectHorizontallyCode,
        List.cons_append, List.nil_append, UInt16.reduceAdd] at h; simp [h]
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 200)).run ⟨⟨0xB35A, a, x, y, sp-2, p⟩, ram, prg, cyc, bad⟩).2 = f
  rcases hs with rfl | rfl <;>
    sym_run hrun [hcode, hr1, hr2, hr3, hI, animRam_frame, frictionRam_frame, mphRam_frame] until 45932
      calls [animSpeed_call, imposeFriction_call, movePlayerHorizontally_call]
  all_goals
    intros
    clear hcode hr1 hr2 hr3 hacode hfcode hhcode
    subst hrun
    subst_vars
    call_finish [ogRam, ogZ, ogN, ogEnd, ogA, animRam_frame, frictionRam_frame, mphRam_frame]

end


theorem ogRam_above (sp : UInt8) (hs : Depth sp) (ram : Ram) (i : UInt16) (h1 : 0x100 + (sp-2).toUInt16 < i) (h2 : i < 0x200) : ogRam sp ram i = ram i := by
  have a1 : (i == 0x70C || i == 0x703 || i == 0x57 || i == 0x705 || i == 0x45) = false := by
    rcases hs with rfl | rfl <;> revert h1 h2 <;> bv_decide
  have a2 : (i == 0x705 || i == 0x57 || i == 0x700) = false := by rcases hs with rfl | rfl <;> revert h1 h2 <;> bv_decide
  have a3 : (i == 0x400 || i == 0x86 || i == 0x6D || i == 0 || i == 1 || i == 2 ||
      i == (0x100 ||| (sp-4 : UInt8).toUInt16) &&& 0x7FF) = false := by rcases hs with rfl | rfl <;> revert h1 h2 <;> bv_decide
  have b : (i == (0xFD + sp.toUInt16)) = false ∧ (i == (0xFE + sp.toUInt16)) = false ∧ (i == 0x6FF) = false ∧ (i == 51) = false := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rcases hs with rfl | rfl <;> revert h1 h2 <;> bv_decide)
  obtain ⟨b1, b2, b3, b4⟩ := b
  unfold ogRam ogZ ogN ogEnd
  cases ram 0x0C == 0 <;>
    simp only [Bool.cond_true, Bool.cond_false, b1, b2, b3, b4, mphRam_frame _ _ _ a3,
      frictionRam_frame _ _ _ a2, animRam_frame _ _ a1]


theorem pushG_agree (sp : UInt8) (hs : Depth sp) (lo : UInt8) (r : Ram) : Agree Junk (pushG sp lo r) r := by
  intro i hi
  simp only [Junk] at hi
  unfold pushG
  rcases hs with rfl | rfl <;> bv_decide

theorem ground_agree (sp : UInt8) (hs : Depth sp) (ram : Ram) : Agree Junk (ogRam sp ram) (onGroundApply ram) := by
  have h1 : Agree Junk (animRam (pushG sp 92 ram)) (animApply ram) := by
    rw [anim_eq]; exact animApply_respects _ _ (pushG_agree sp hs _ _)
  -- the RAM `ImposeFriction` starts from, and the model's
  have h2 : ∀ (R : Ram) (R' : Ram), Agree Junk R R' →
      Agree Junk (ogEnd sp (pushG sp 104 (frictionRam (ram 0x0C) (pushG sp 101 R))))
        ((mphApply (fricApply (ram 0x0C) R')).set 0x6FF (mphOf (fricApply (ram 0x0C) R')).a) := by
    intro R R' hR
    have hf : Agree Junk (pushG sp 104 (frictionRam (ram 0x0C) (pushG sp 101 R))) (fricApply (ram 0x0C) R') := by
      refine (pushG_agree sp hs _ _).trans ?_
      rw [fric_eq]; exact fricApply_respects _ _ _ ((pushG_agree sp hs _ _).trans hR)
    have hm := (mph_agree (sp-4) (by rcases hs with rfl | rfl <;> decide) _).trans (mphApply_respects _ _ hf)
    have := agree_bif_set hm 0x6FF ((mphOf (fricApply (ram 0x0C) R')).a)
    intro i hi
    rw [← this i hi]
    simp only [ogEnd, ogA_eq, mphOf_respects hf]
  intro i hi
  unfold onGroundApply
  simp only [ogRam]
  by_cases hz : ram 0x0C = 0
  · simp only [hz, beq_self_eq_true, Bool.cond_true, ite_true]
    have := h2 _ _ h1 i hi
    simp only [ogZ, hz] at this ⊢; exact this
  · have hz' : (ram 0x0C == 0) = false := by simp [hz]
    simp only [hz', Bool.cond_false, hz, ite_false]
    exact h2 _ _ (agree_bif_set h1 0x33 (ram 0x0C)) i hi



theorem ground_ok :
    checked 0xB35A 0xF1 0xB36C (cfg "entry B35A F1\nexit B36C\n") [] = true ∧
    checked 0xB35A 0xF3 0xB36C (cfg "entry B35A F3\nexit B36C\n") [] = true := by native_decide

theorem ground {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (st : ShiftStable s stk)
    (hk : FnKeeps I onGroundApply) : ShiftStep I (s-2) (moveFrame s stk) 0xB35A 0xB36C onGroundApply := by
  intro r
  refine piece 200 (s := s-2) (u := s-2) (f := ogRam s) ?_ ?_
    (shiftPost (move_stable hs st) hk onGroundApply_respM (ground_agree s hs) (ogRam_above s hs))
  · intro c h
    refine ⟨h.here,?_⟩
    rcases hs with rfl | rfl
    · exact ⟨_,_,ground_ok.1,by simp⟩
    · exact ⟨_,_,ground_ok.2,by simp⟩
  intro c h hc hi
  obtain ⟨a,b,d,e⟩ := rom_og
  exact ground_call s hs 0xB36C (by intro a ha; revert ha; bv_decide) 0 _ _ _ _ _ _ _ _
    (codeAt_rom hc a (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc b (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc d (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc e (Nat.le_of_ble_eq_true rfl)) hi

theorem return_call (sp : UInt8) (hs : Depth sp) (m : Nat) (a x y p : UInt8) (ram prg : Ram)
    (cyc : UInt64) (bad : Bool) (hr : prg 0x336C = 0x60) (hi : (p &&& 4 == 0) = false)
    (hl : ram (0xFF + sp.toUInt16) = 0x2D) (hh : ram (0x100 + sp.toUInt16) = 0xB1) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) 0xB12E (m + 4)).run ⟨⟨0xB36C,a,x,y,sp-2,p⟩,ram,prg,cyc,bad⟩).2 =
      ((CPU.runTo 0xB12E (j + m)).run ⟨⟨0xB12E,a',x',y',sp,p'⟩,ram,prg,c',bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  generalize hrun : ((CPU.runTo (σ := Plain) 0xB12E (m + 4)).run ⟨⟨0xB36C,a,x,y,sp-2,p⟩,ram,prg,cyc,bad⟩).2 = f
  rcases hs with rfl | rfl <;> simp at hl hh <;> sym_run hrun [hr,hi,hl,hh] until 0xB12E
  all_goals
    intros; subst hrun; call_finish []

theorem ret_ok :
    checked 0xB36C 0xF1 0xB12E (cfg "entry B36C F1\nexit B12E\ncell 1f2 2d\ncell 1f3 b1\n")
      [(0x1F2,.set [0x2D]),(0x1F3,.set [0xB1])] = true ∧
    checked 0xB36C 0xF3 0xB12E (cfg "entry B36C F3\nexit B12E\ncell 1f4 2d\ncell 1f5 b1\n")
      [(0x1F4,.set [0x2D]),(0x1F5,.set [0xB1])] = true := by native_decide

theorem ground_ret {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (r : Ram) :
    Run (ShiftStage I r 0xB36C (s-2) (moveFrame s stk)) [0xB36C,0xB12E] 0xB12E
      (ShiftStage I r 0xB12E s stk) := by
  refine piece 4 (s := s-2) (u := s) (f := id) ?_ ?_ ?_
  · intro c h
    obtain ⟨l,u,_⟩ := h.frm
    refine ⟨h.here,?_⟩
    rcases hs with rfl | rfl <;> simp at l u
    · exact ⟨_,_,ret_ok.1,by simp [VS.mem,l,u]⟩
    · exact ⟨_,_,ret_ok.2,by simp [VS.mem,l,u]⟩
  · intro c h hc hi
    have rom : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x336C [0x60] = true := by native_decide
    exact return_call s hs 0 _ _ _ _ _ _ _ _ (codeAt_rom hc rom (Nat.le_of_ble_eq_true rfl)).1 hi h.frm.1 h.frm.2.1
  intro c d h hd eq
  refine ⟨hd,?_,?_,?_⟩ <;> rw [eq]
  · exact h.agree
  · exact h.inv
  · exact h.frm.2.2

structure GroundKeeps (I : Ram → Prop) : Prop where
  physics : FnKeeps I msPreApply
  timer : FnKeeps I (fun x => x.set 0x789 0x18)
  state : FnKeeps I onGroundApply

theorem walk {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (st : ShiftStable s stk)
    (hk : GroundKeeps I) (G : Fns0) (r : Ram) (hn : r 0x1D ≠ 3)
    (hz : msPreApply r 0x70B = 0) (hg : msPreApply r 0x1D = 0) :
    Movement I s stk G.full r := by
  have e : G.full.msPre r = msPreApply r := by
    change (if r 0x1D = 3 then G.msPre r else msPreApply r) = _
    simp only [hn,ite_false]
  have em : movePart G.full (G.full.msPre r) = onGroundApply ((msPreApply r).set 0x789 0x18) := by
    rw [e]; simp [movePart,hz,hg]
  unfold Movement
  rw [em]
  exact run_dom ((((ms hs st hk.physics r hn).then (dispatch hs st hk.timer _ hz hg)).then
    (ground hs st hk.state _)).then (ground_ret hs _)) (by decide)

#print axioms walk
end Smb.Sim.Shifted
