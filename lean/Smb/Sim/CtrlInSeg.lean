import Smb.Data.ProofRom
import Smb.Sim.Ctrl2Seg

/-!
# `PlayerCtrlRoutine` `$B0E9` → `$B12B` (`S = $F7`): the joypad bits

Same recipe as `Ctrl2Seg`: `ctrlIn_call` (`Plain`, no calls, RAM `ctrlInApply ram`), `ctrlIn_seg` (box table,
`post_of_call`), `done_ctrlIn` (the `Segs.ctrlIn` field), `keeps_ctrlIn` (it keeps `InvS`).
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

def ctrlInCode : List UInt8 := smbPrg% 0xB0E9 66

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem ctrlIn_call (stop : UInt16) (hstop : ∀ a : UInt16, (0xB0E9 ≤ a && a ≤ 0xB12A) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x30E9 ctrlInCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB0E9, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB12B, a', x', y', 0xF7, p'⟩, ctrlInApply ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, ctrlInCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB0E9, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI] until 0xB12B
  all_goals
    intros
    clear hcode
    subst hrun
    subst_vars
    call_finish [ctrlInApply, ctrlInJoy, ctrlInClear, ctrlInDown]

def textCI : String := "entry B0E9 F7\nexit B12B\ntrack 0 f\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cCI : Config.C := Config.parse textCI
def tabCI : Table := cCI.tableWith G0 Smb.prg

def checkCI : Bool :=
  checkM Slice.rom cCI.exitFn cCI.protFn G0 tabCI && cCI.exit == [0xB12B] && cCI.prot.isEmpty &&
  entryIn G0 tabCI (topBox 0xB0E9 0xF7) && allBoxes tabCI segBoxOk

theorem checkCI_ok : checkCI = true := by native_decide

theorem rom_ci : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x30E9 ctrlInCode = true := by native_decide

theorem ctrlIn_seg :
    SegOk (fun c => At 0xB0E9 0xF7 c ∧ True) (fun a => !(tabCI.at a).isEmpty) 0xB12B
      (fun c c' => At 0xB12B 0xF7 c' ∧ Agree Junk c'.p.ram (ctrlInApply c.p.ram) ∧ Above 0xF7 c.p.ram c'.p.ram) := by
  have hk := checkCI_ok
  simp only [checkCI, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_pre (seg_of_table h1 (fun a ha => by simp [Config.C.exitFn, h2, ha])
    (fun i => by simp [Config.C.protFn, Config.inR, h3]) h4 h5 ?_) (fun _ h => h.1)
  intro δ _ t hpre k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := ctrlIn_call 0xB12B (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc rom_ci (Nat.le_of_ble_eq_true rfl)) hI
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB12B (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (ctrlInApply t.p.ram); rw [hp]; exact fun _ _ => rfl
  · intro i h1 h2
    show (Plan.Mach.run k t).p.ram i = _; rw [hp]
    have a1 : (i == 0x6FC) = false := by revert h1 h2; bv_decide
    have a2 : (i == 0x0A) = false := by revert h1 h2; bv_decide
    have a3 : (i == 0x0C) = false := by revert h1 h2; bv_decide
    have a4 : (i == 0x0B) = false := by revert h1 h2; bv_decide
    simp only [ctrlInApply, a1, a2, a3, a4, Bool.cond_false, Bool.cond_self]
    rfl

theorem dom_CI : (List.range 65536).all (fun n => !(!(tabCI.at n.toUInt16).isEmpty) || dV [0xB0E9, 0xB12B] n.toUInt16) = true := by
  native_decide

theorem ctrlIn_respM : RespM ctrlInApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  simp only [ctrlInApply, ctrlInJoy, ctrlInClear, ctrlInDown, e 0x0E mc, e 0x74E mc, e 0xB5 mc, e 0xCE mc,
    e 0x6FC mc, e 0x1D mc, e i hi]

theorem done_ctrlIn {Inv : Ram → Prop} (hK : FnKeeps Inv ctrlInApply) :
    ∀ r, StSeg Inv r 0xB0E9 0xF7 (ctrlInApply r) 0xB12B 0xF7 :=
  fun _ => fn_stage (C := fun _ => True) ctrlIn_seg (dom_of_all dom_CI) ctrlIn_respM hK (fun _ _ _ => trivial)

theorem invS_cells_ci : (invSpecs.all fun L => L.cells.all fun c => c != 0x6FC && c != 0x0A && c != 0x0B && c != 0x0C) = true := by
  native_decide

theorem keeps_ctrlIn : FnKeeps InvS ctrlInApply := by
  refine fnKeeps_invS fun L hL c hc => ⟨(cell_facts hL hc).1, fun x => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_ci L hL) c hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  have a1 : (c == 0x6FC) = false := by simpa using this.1.1.1
  have a2 : (c == 0x0A) = false := by simpa using this.1.1.2
  have a4 : (c == 0x0B) = false := by simpa using this.1.2
  have a3 : (c == 0x0C) = false := by simpa using this.2
  simp only [ctrlInApply, a1, a2, a3, a4, Bool.cond_false, Bool.cond_self]

end Smb.Sim
