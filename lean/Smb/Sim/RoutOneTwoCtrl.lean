import Smb.Sim.RoutOneTwoSide
import Smb.Sim.RelSeg

/-! Shifted controller pieces for both nested AutoControlPlayer sites.
Reuses code facts and read-set proofs from CtrlInSeg, Ctrl2Seg, RelSeg,
HoleSeg. Their symbolic calls specialize S to $F7, so adapt those calls
to the two deeper stacks and recheck the tables. -/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play
open RoutOneTwo

def ShiftStable (s : UInt8) (stk : Ram → Prop) : Prop :=
  ∀ x y, stk x → Above s x y → stk y

def ShiftStep (I : Ram → Prop) (s : UInt8) (stk : Ram → Prop)
    (a b : UInt16) (f : Ram → Ram) : Prop :=
  ∀ r, Run (ShiftStage I r a s stk) [a,b] b (ShiftStage I (f r) b s stk)

namespace Shifted
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

def Depth (s : UInt8) : Prop := s = 0xF3 ∨ s = 0xF5

theorem shiftPost {I stk : Ram → Prop} {s : UInt8} {a b : UInt16} {f g : Ram → Ram}
    (hs : ShiftStable s stk) (hk : FnKeeps I f) (hr : RespM f)
    (ha : ∀ r, Agree Junk (g r) (f r)) (hab : ∀ r, Above s r (g r)) {r : Ram}
    (c d : Plan.Core) (h : ShiftStage I r a s stk c) (hd : At b s d) (eq : d.p.ram = g c.p.ram) :
    ShiftStage I (f r) b s stk d := by
  have hag : Agree Junk d.p.ram (f c.p.ram) := by rw [eq]; exact ha _
  refine ⟨hd,(agreeM_of_agree hag).trans (hr _ _ h.agree),hk _ _ h.inv hag,hs _ _ h.frm ?_⟩
  rw [eq]; exact hab _

theorem ctrlIn_call (sp : UInt8) (hs : Depth sp) (stop : UInt16) (hstop : ∀ a : UInt16, (0xB0E9 ≤ a && a ≤ 0xB12A) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x30E9 ctrlInCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 45)).run ⟨⟨0xB0E9, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB12B, a', x', y', sp, p'⟩, ctrlInApply ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, ctrlInCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 45)).run ⟨⟨0xB0E9, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI] until 0xB12B
  all_goals
    intros
    clear hcode
    subst hrun
    subst_vars
    call_finish [ctrlInApply, ctrlInJoy, ctrlInClear, ctrlInDown]

theorem ctrlIn_F3 : checked 0xB0E9 0xF3 0xB12B
    (cfg "entry B0E9 F3\nexit B12B\n") [] = true := by native_decide

theorem ctrlIn_F5 : checked 0xB0E9 0xF5 0xB12B
    (cfg "entry B0E9 F5\nexit B12B\n") [] = true := by native_decide

theorem ctrlIn {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (st : ShiftStable s stk)
    (hk : FnKeeps I ctrlInApply) : ShiftStep I s stk 0xB0E9 0xB12B ctrlInApply := by
  intro r
  refine piece 45 (s := s) (u := s) (f := ctrlInApply) ?_ ?_
    (shiftPost st hk ctrlIn_respM (fun _ _ _ => rfl) ?_)
  · intro c h
    refine ⟨h.here,?_⟩
    rcases hs with rfl | rfl
    · exact ⟨_,_,ctrlIn_F3,by simp⟩
    · exact ⟨_,_,ctrlIn_F5,by simp⟩
  · intro c h hc hi
    exact ctrlIn_call s hs 0xB12B (by intro a h; revert h; bv_decide) 0 _ _ _ _ _ _ _ _
      (codeAt_rom hc rom_ci (Nat.le_of_ble_eq_true rfl))
      hi
  · intro x i lo up
    unfold ctrlInApply
    rcases hs with rfl | rfl <;> bv_decide

theorem ctrl2_call (sp : UInt8) (hs : Depth sp) (stop : UInt16) (hstop : ∀ a : UInt16, (0xB12E ≤ a && a ≤ 0xB14B) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x312E ctrl2Code) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 45)).run ⟨⟨0xB12E, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB14C, a', x', y', sp, p'⟩, ctrl2Apply ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, ctrl2Code, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 45)).run ⟨⟨0xB12E, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI] until 0xB14C
  all_goals
    intros
    clear hcode
    subst hrun
    subst_vars
    call_finish [ctrl2Apply]

theorem ctrl2_F3 : checked 0xB12E 0xF3 0xB14C
    (cfg "entry B12E F3\nexit B14C\n") [] = true := by native_decide

theorem ctrl2_F5 : checked 0xB12E 0xF5 0xB14C
    (cfg "entry B12E F5\nexit B14C\n") [] = true := by native_decide

theorem ctrl2 {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (st : ShiftStable s stk)
    (hk : FnKeeps I ctrl2Apply) : ShiftStep I s stk 0xB12E 0xB14C ctrl2Apply := by
  intro r
  refine piece 45 (s := s) (u := s) (f := ctrl2Apply) ?_ ?_
    (shiftPost st hk ctrl2_respM (fun _ _ _ => rfl) ?_)
  · intro c h
    refine ⟨h.here,?_⟩
    rcases hs with rfl | rfl
    · exact ⟨_,_,ctrl2_F3,by simp⟩
    · exact ⟨_,_,ctrl2_F5,by simp⟩
  · intro c h hc hi
    exact ctrl2_call s hs 0xB14C (by intro a h; revert h; bv_decide) 0 _ _ _ _ _ _ _ _
      (codeAt_rom hc rom_c2 (Nat.le_of_ble_eq_true rfl))
      hi
  · intro x i lo up
    unfold ctrl2Apply
    rcases hs with rfl | rfl <;> bv_decide

theorem rel_call (sp : UInt8) (hs : Depth sp) (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xB152 || (0xF12A ≤ a && a ≤ 0xF17F)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hj : CodeAt prg 0x3152 jsrRel) (hA : CodeAt prg 0x712A relCodeA) (hB : CodeAt prg 0x7142 relCodeB)
    (hC : CodeAt prg 0x7171 relCodeC) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 45)).run ⟨⟨0xB152, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB155, a', x', y', sp, p'⟩, relRamS ram (0x100 + sp.toUInt16 - 3) 0x44 0xF1 0x54 0xB1, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, jsrRel, relCodeA, relCodeB, relCodeC, UInt16.reduceAdd] at hj hA hB hC
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 45)).run ⟨⟨0xB152, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = f
  rcases hs with rfl | rfl <;>
    sym_run hrun [hj, hA, hB, hC, hI] until 0xB155
  all_goals
    intros
    clear hj hA hB hC
    subst hrun
    subst_vars
    call_finish [relRamS]

theorem rel_F3 : checked 0xB152 0xF3 0xB155
    (cfg "entry B152 F3\nexit B155\n") [] = true := by native_decide

theorem rel_F5 : checked 0xB152 0xF5 0xB155
    (cfg "entry B152 F5\nexit B155\n") [] = true := by native_decide

theorem rel {I stk : Ram → Prop} {s : UInt8} (hs : Depth s) (st : ShiftStable s stk)
    (hk : FnKeeps I relApply) : ShiftStep I s stk 0xB152 0xB155 relApply := by
  intro r
  refine piece 45 (s := s) (u := s) (f := (fun r => relRamS r (0x100 + s.toUInt16 - 3) 0x44 0xF1 0x54 0xB1)) ?_ ?_
    (shiftPost (g := fun x => relRamS x (0x100 + s.toUInt16 - 3) 0x44 0xF1 0x54 0xB1) st hk rel_respM ?_ ?_)
  · intro c h
    refine ⟨h.here,?_⟩
    rcases hs with rfl | rfl
    · exact ⟨_,_,rel_F3,by simp⟩
    · exact ⟨_,_,rel_F5,by simp⟩
  · intro c h hc hi
    exact rel_call s hs 0xB155 (by intro a h; revert h; bv_decide) 0 _ _ _ _ _ _ _ _
      (codeAt_rom hc rom_r1.1 (Nat.le_of_ble_eq_true rfl))
      (codeAt_rom hc rom_r1.2.1 (Nat.le_of_ble_eq_true rfl))
      (codeAt_rom hc rom_r1.2.2.1 (Nat.le_of_ble_eq_true rfl))
      (codeAt_rom hc rom_r1.2.2.2 (Nat.le_of_ble_eq_true rfl))
      hi
  · intro x i hi
    simp only [Junk] at hi
    unfold relRamS relApply
    rcases hs with rfl | rfl <;> bv_decide
  · intro x i lo up
    unfold relRamS
    rcases hs with rfl | rfl <;> bv_decide

end Shifted
end Smb.Sim
