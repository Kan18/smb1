import Smb.Sim.RoutOneTwoHole

/-! Reuse Routine.ScrollHandler.scrollHandler_call at its actual stack
depth, and ScrollSeg's read-set theorem to compare with scrollApply. -/
namespace Smb.Sim.Shifted
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play
open RoutOneTwo
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

def pushScroll (s : UInt8) (r : Ram) : Ram := fun i =>
  bif i == 0xFF + s.toUInt16 then 0x4E else bif i == 0x100 + s.toUInt16 then 0xB1 else r i

def scrollOut (s : UInt8) (r : Ram) := scrollRam (s-2) (pushScroll s r)
theorem scr498 (r : Ram) : scrollRam 0xF1 r 0x1F2 = r 0x1F2 := by sym_exec [scrollRam,gxoRam,scrMid]
theorem scr499 (r : Ram) : scrollRam 0xF1 r 0x1F3 = r 0x1F3 := by sym_exec [scrollRam,gxoRam,scrMid]
theorem scr500 (r : Ram) : scrollRam 0xF3 r 0x1F4 = r 0x1F4 := by sym_exec [scrollRam,gxoRam,scrMid]
theorem scr501 (r : Ram) : scrollRam 0xF3 r 0x1F5 = r 0x1F5 := by sym_exec [scrollRam,gxoRam,scrMid]
section
attribute [local irreducible] scrollRam

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem scroll_call (sp : UInt8) (hs : Depth sp) (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xB14C ≤ a && a ≤ 0xB14E || 0xAF93 ≤ a && a ≤ 0xB033 || 0xB038 ≤ a && a ≤ 0xB049 ||
      0xF1F6 ≤ a && a ≤ 0xF22A || 0xF26D ≤ a && a ≤ 0xF281) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hsite : CodeAt prg 0x314C scrSiteCode) (hrts : prg 0x3033 = 0x60) (hcode : CodeAt prg 0x2F93 scrollCode)
    (htab : CodeAt prg 0x71E3 xOffscreenBitsData) (hgcode : CodeAt prg 0x71F3 getXOffscreenBitsCode)
    (hdcode : CodeAt prg 0x726D dividePDiffCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 220)).run ⟨⟨0xB14C, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB14F, a', x', y', sp, p'⟩, scrollOut sp ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, scrSiteCode, UInt16.reduceAdd] at hsite
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 220)).run ⟨⟨0xB14C, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = f
  rcases hs with rfl | rfl <;>
    sym_run hrun [hsite, hrts, hI, scr498, scr499, scr500, scr501] until 0xB14F calls [scrollHandler_call]
  all_goals
    intros
    clear hsite hcode htab hgcode hdcode
    subst hrun
    subst_vars
    call_finish [scrollOut, pushScroll, scr498, scr499, scr500, scr501]

end

theorem scroll_agrees {s : UInt8} (hs : Depth s) (r : Ram) :
    Agree Junk (scrollOut s r) (scrollApply r) := by
  intro i hi
  have hj : (decide (i < 8) || (decide (0x180 ≤ i) && decide (i ≤ 0x1F9))) = false := by
    simp only [Junk] at hi; revert hi; bv_decide
  simp only [scrollOut,scrollApply,hj,Bool.cond_false]
  rw [scrollRam_congr (s-2) (pushScroll s r) r i]
  · simp only [Junk] at hi
    unfold scrollRam gxoRam
    rcases hs with rfl | rfl <;> bv_decide
  · intro a ha
    simp only [scrReads,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases hs with rfl | rfl <;>
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [Junk] at hi
    unfold pushScroll
    rcases hs with rfl | rfl <;> bv_decide

theorem scroll_above {s : UInt8} (hs : Depth s) (r : Ram) : Above s r (scrollOut s r) := by
  intro i lo hi
  by_cases hj : Junk i
  · unfold scrollOut scrollRam gxoRam scrMid pushScroll
    rcases hs with rfl | rfl <;> bv_decide
  · rw [scroll_agrees hs r i hj, ← scroll_agree r i hj]
    apply scrollApply_above _ _ _ hi
    simp only [Junk] at hj
    rcases hs with rfl | rfl <;> bv_decide

theorem scroll_F3 : checked 0xB14C 0xF3 0xB14F (cfg "entry B14C F3\nexit B14F\n") [] = true := by native_decide
theorem scroll_F5 : checked 0xB14C 0xF5 0xB14F (cfg "entry B14C F5\nexit B14F\n") [] = true := by native_decide

theorem scroll {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (st : ShiftStable s stk)
    (hk : FnKeeps I scrollApply) : ShiftStep I s stk 0xB14C 0xB14F scrollApply := by
  intro r
  refine piece 220 (s := s) (u := s) (f := scrollOut s) ?_ ?_
    (shiftPost st hk scrollApply_respM (scroll_agrees hs) (scroll_above hs))
  · intro c h
    refine ⟨h.here,?_⟩
    rcases hs with rfl | rfl
    · exact ⟨_,_,scroll_F3,by simp⟩
    · exact ⟨_,_,scroll_F5,by simp⟩
  · intro c h hc hi
    obtain ⟨r1,r2,r3,r4,r5,r6⟩ := rom_sc
    exact scroll_call s hs 0xB14F (by intro a h; revert h; bv_decide) 0 _ _ _ _ _ _ _ _
      (codeAt_rom hc r1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc r6 (Nat.le_of_ble_eq_true rfl)).1
      (codeAt_rom hc r2 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc r3 (Nat.le_of_ble_eq_true rfl))
      (codeAt_rom hc r4 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc r5 (Nat.le_of_ble_eq_true rfl)) hi

end Smb.Sim.Shifted
