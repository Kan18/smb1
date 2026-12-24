import Smb.Data.ProofRom
import Smb.Sim.ScrollSeg
import Smb.Sim.SpikeInv
import Smb.Model.Play.Ctrl

/-!
# `PlayerCtrlRoutine` `$B12E` → `$B14C` (`S = $F7`): the bounding-box control and moving direction

`ctrl2_call`: the `Plain` theorem (no calls), RAM `ctrl2Apply ram` exactly. `ctrl2_seg`: on `Mach δ`, safety from
a box table, the post-state through `post_of_call`. `done_ctrl2`: the `Segs.ctrl2` field; `keeps_ctrl2`: it keeps
`InvS`.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

def ctrl2Code : List UInt8 := smbPrg% 0xB12E 30

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem ctrl2_call (stop : UInt16) (hstop : ∀ a : UInt16, (0xB12E ≤ a && a ≤ 0xB14B) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x312E ctrl2Code) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0xB12E, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB14C, a', x', y', 0xF7, p'⟩, ctrl2Apply ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, ctrl2Code, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0xB12E, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI] until 0xB14C
  all_goals
    intros
    clear hcode
    subst hrun
    subst_vars
    call_finish [ctrl2Apply]

def textC2 : String := "entry B12E F7\nexit B14C\ntrack 0 f\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cC2 : Config.C := Config.parse textC2
def tabC2 : Table := cC2.tableWith G0 Smb.prg

def checkC2 : Bool :=
  checkM Slice.rom cC2.exitFn cC2.protFn G0 tabC2 && cC2.exit == [0xB14C] && cC2.prot.isEmpty &&
  entryIn G0 tabC2 (topBox 0xB12E 0xF7) && allBoxes tabC2 segBoxOk

theorem checkC2_ok : checkC2 = true := by native_decide

theorem rom_c2 : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x312E ctrl2Code = true := by native_decide

theorem ctrl2_seg :
    SegOk (fun c => At 0xB12E 0xF7 c ∧ True) (fun a => !(tabC2.at a).isEmpty) 0xB14C
      (fun c c' => At 0xB14C 0xF7 c' ∧ Agree Junk c'.p.ram (ctrl2Apply c.p.ram) ∧ Above 0xF7 c.p.ram c'.p.ram) := by
  have hk := checkC2_ok
  simp only [checkC2, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_pre (seg_of_table h1 (fun a ha => by simp [Config.C.exitFn, h2, ha])
    (fun i => by simp [Config.C.protFn, Config.inR, h3]) h4 h5 ?_) (fun _ h => h.1)
  intro δ _ t hpre k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := ctrl2_call 0xB14C (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc rom_c2 (Nat.le_of_ble_eq_true rfl)) hI
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB14C (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (ctrl2Apply t.p.ram); rw [hp]; exact fun _ _ => rfl
  · intro i h1 h2
    show (Plan.Mach.run k t).p.ram i = _; rw [hp]
    have a1 : (i == 0x499) = false := by revert h1 h2; bv_decide
    have a2 : (i == 0x45) = false := by revert h1 h2; bv_decide
    simp only [ctrl2Apply, a1, a2, Bool.false_and, Bool.cond_false]
    rfl

theorem dom_C2 : (List.range 65536).all (fun n => !(!(tabC2.at n.toUInt16).isEmpty) || dV [0xB12E, 0xB14C] n.toUInt16) = true := by
  native_decide

theorem ctrl2_respM : RespM ctrl2Apply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  simp only [ctrl2Apply, e 0x754 mc, e 0x714 mc, e 0x57 mc, e i hi]

theorem done_ctrl2 {Inv : Ram → Prop} (hK : FnKeeps Inv ctrl2Apply) :
    ∀ r, StSeg Inv r 0xB12E 0xF7 (ctrl2Apply r) 0xB14C 0xF7 :=
  fun _ => fn_stage (C := fun _ => True) ctrl2_seg (dom_of_all dom_C2) ctrl2_respM hK (fun _ _ _ => trivial)

theorem invS_cells_c2 : (invSpecs.all fun L => L.cells.all fun c => c != 0x499 && c != 0x45) = true := by
  native_decide

theorem keeps_ctrl2 : FnKeeps InvS ctrl2Apply := by
  refine fnKeeps_invS fun L hL c hc => ⟨(cell_facts hL hc).1, fun x => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_c2 L hL) c hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  have a1 : (c == 0x499) = false := by simpa using this.1
  have a2 : (c == 0x45) = false := by simpa using this.2
  simp only [ctrl2Apply, a1, a2, Bool.false_and, Bool.cond_false]

end Smb.Sim
