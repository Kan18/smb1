import Smb.Data.ProofRom
import Smb.Sim.SpikeP

/-!
# `RelativePlayerPosition` (`$F12A`), called at `$B152` (`S = $F7`) and `$AF13` (`S = $F9`)

`rel_call`/`rel2_call` (`Plain`): from the `jsr`, the run returns to the next instruction with RAM `relApply ram`
except the two return-address bytes the calls push (`Junk`). `rel_seg`/`rel2_seg` (`Mach δ`): safety from a
box table, the post-state through `post_of_call`. `done_rel`/`done_rel2`: the `Hyps.rel`/`Hyps.rel2` fields;
`keepsP_rel`: it keeps `InvQ`.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

def relCodeA : List UInt8 := smbPrg% 0xF12A 7
def relCodeB : List UInt8 := smbPrg% 0xF142 6
def relCodeC : List UInt8 := smbPrg% 0xF171 15
def jsrRel : List UInt8 := smbPrg% 0xAF13 3

/-- The RAM after the run: `relApply` and the four bytes the two `jsr`s push at `lo`..`lo+3`. -/
def relRamS (ram : Ram) (lo : UInt16) (b0 b1 b2 b3 : UInt8) : Ram :=
  fun i => bif i == 0x3AD then ram 0x86 - ram 0x71C else bif i == 0x3B8 then ram 0xCE else
    bif i == lo then b0 else bif i == lo + 1 then b1 else bif i == lo + 2 then b2 else bif i == lo + 3 then b3
    else ram i

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem rel_call (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xB152 || (0xF12A ≤ a && a ≤ 0xF17F)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hj : CodeAt prg 0x3152 jsrRel) (hA : CodeAt prg 0x712A relCodeA) (hB : CodeAt prg 0x7142 relCodeB)
    (hC : CodeAt prg 0x7171 relCodeC) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0xB152, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB155, a', x', y', 0xF7, p'⟩, relRamS ram 0x1F4 0x44 0xF1 0x54 0xB1, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, jsrRel, relCodeA, relCodeB, relCodeC, UInt16.reduceAdd] at hj hA hB hC
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0xB152, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hj, hA, hB, hC, hI] until 0xB155
  all_goals
    intros
    clear hj hA hB hC
    subst hrun
    subst_vars
    call_finish [relRamS]

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem rel2_call (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xAF13 || (0xF12A ≤ a && a ≤ 0xF17F)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hj : CodeAt prg 0x2F13 jsrRel) (hA : CodeAt prg 0x712A relCodeA) (hB : CodeAt prg 0x7142 relCodeB)
    (hC : CodeAt prg 0x7171 relCodeC) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0xAF13, a, x, y, 0xF9, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xAF16, a', x', y', 0xF9, p'⟩, relRamS ram 0x1F6 0x44 0xF1 0x15 0xAF, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, jsrRel, relCodeA, relCodeB, relCodeC, UInt16.reduceAdd] at hj hA hB hC
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0xAF13, a, x, y, 0xF9, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hj, hA, hB, hC, hI] until 0xAF16
  all_goals
    intros
    clear hj hA hB hC
    subst hrun
    subst_vars
    call_finish [relRamS]

def textR1 : String := "entry B152 F7\nexit B155\ntrack 1e0 1ff\ntrack 0 f\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cR1 : Config.C := Config.parse textR1
def tabR1 : Table := cR1.tableWith G0 Smb.prg

def checkR1 : Bool :=
  checkM Slice.rom cR1.exitFn cR1.protFn G0 tabR1 && cR1.exit == [0xB155] && cR1.prot.isEmpty &&
  entryIn G0 tabR1 (topBox 0xB152 0xF7) && allBoxes tabR1 segBoxOk

theorem checkR1_ok : checkR1 = true := by native_decide

theorem rom_r1 : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3152 jsrRel = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x712A relCodeA = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x7142 relCodeB = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x7171 relCodeC = true := by native_decide

theorem agree_r1 (ram : Ram) : Agree Junk (relRamS ram 0x1F4 0x44 0xF1 0x54 0xB1) (relApply ram) := by
  intro i hi
  have a1 : (i == 0x1F4) = false ∧ (i == 0x1F4 + 1) = false ∧ (i == 0x1F4 + 2) = false ∧ (i == 0x1F4 + 3) = false := by
    simp only [Junk, not_or, not_and, UInt16.not_le] at hi
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (revert hi; bv_decide)
  obtain ⟨e1, e2, e3, e4⟩ := a1
  simp only [relRamS, relApply, e1, e2, e3, e4, Bool.cond_false]
  cases h1 : i == 0x3AD <;> cases h2 : i == 0x3B8 <;> simp_all

theorem rel1_seg :
    SegOk (fun c => At 0xB152 0xF7 c ∧ True) (fun a => !(tabR1.at a).isEmpty) 0xB155
      (fun c c' => At 0xB155 0xF7 c' ∧ Agree Junk c'.p.ram (relApply c.p.ram) ∧ Above 0xF7 c.p.ram c'.p.ram) := by
  have hk := checkR1_ok
  simp only [checkR1, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_pre (seg_of_table h1 (fun a ha => by simp [Config.C.exitFn, h2, ha])
    (fun i => by simp [Config.C.protFn, Config.inR, h3]) h4 h5 ?_) (fun _ h => h.1)
  intro δ _ t hpre k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  have hr := rom_r1
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := rel_call 0xB155 (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc hr.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2.1 (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc hr.2.2.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2.2.2 (Nat.le_of_ble_eq_true rfl)) hI
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB155 (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (relApply t.p.ram); rw [hp]; exact agree_r1 _
  · intro i h1 h2
    show (Plan.Mach.run k t).p.ram i = _; rw [hp]
    have a1 : (i == 0x3AD) = false ∧ (i == 0x3B8) = false ∧ (i == 0x1F4) = false ∧ (i == 0x1F4 + 1) = false ∧
        (i == 0x1F4 + 2) = false ∧ (i == 0x1F4 + 3) = false := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert h1 h2; bv_decide)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := a1
    simp only [relRamS, e1, e2, e3, e4, e5, e6, Bool.cond_false]
    rfl

theorem dom_R1 : (List.range 65536).all (fun n => !(!(tabR1.at n.toUInt16).isEmpty) || dV [0xB152, 0xB155] n.toUInt16) = true := by
  native_decide

def textR2 : String := "entry AF13 F9\nexit AF16\ntrack 1e0 1ff\ntrack 0 f\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cR2 : Config.C := Config.parse textR2
def tabR2 : Table := cR2.tableWith G0 Smb.prg

def checkR2 : Bool :=
  checkM Slice.rom cR2.exitFn cR2.protFn G0 tabR2 && cR2.exit == [0xAF16] && cR2.prot.isEmpty &&
  entryIn G0 tabR2 (topBox 0xAF13 0xF9) && allBoxes tabR2 segBoxOk

theorem checkR2_ok : checkR2 = true := by native_decide

theorem rom_r2 : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x2F13 jsrRel = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x712A relCodeA = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x7142 relCodeB = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x7171 relCodeC = true := by native_decide

theorem agree_r2 (ram : Ram) : Agree Junk (relRamS ram 0x1F6 0x44 0xF1 0x15 0xAF) (relApply ram) := by
  intro i hi
  have a1 : (i == 0x1F6) = false ∧ (i == 0x1F6 + 1) = false ∧ (i == 0x1F6 + 2) = false ∧ (i == 0x1F6 + 3) = false := by
    simp only [Junk, not_or, not_and, UInt16.not_le] at hi
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (revert hi; bv_decide)
  obtain ⟨e1, e2, e3, e4⟩ := a1
  simp only [relRamS, relApply, e1, e2, e3, e4, Bool.cond_false]
  cases h1 : i == 0x3AD <;> cases h2 : i == 0x3B8 <;> simp_all

theorem rel2_seg :
    SegOk (fun c => At 0xAF13 0xF9 c ∧ True) (fun a => !(tabR2.at a).isEmpty) 0xAF16
      (fun c c' => At 0xAF16 0xF9 c' ∧ Agree Junk c'.p.ram (relApply c.p.ram) ∧ Above 0xF9 c.p.ram c'.p.ram) := by
  have hk := checkR2_ok
  simp only [checkR2, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_pre (seg_of_table h1 (fun a ha => by simp [Config.C.exitFn, h2, ha])
    (fun i => by simp [Config.C.protFn, Config.inR, h3]) h4 h5 ?_) (fun _ h => h.1)
  intro δ _ t hpre k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  have hr := rom_r2
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := rel2_call 0xAF16 (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc hr.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2.1 (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc hr.2.2.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2.2.2 (Nat.le_of_ble_eq_true rfl)) hI
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xAF16 (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (relApply t.p.ram); rw [hp]; exact agree_r2 _
  · intro i h1 h2
    show (Plan.Mach.run k t).p.ram i = _; rw [hp]
    have a1 : (i == 0x3AD) = false ∧ (i == 0x3B8) = false ∧ (i == 0x1F6) = false ∧ (i == 0x1F6 + 1) = false ∧
        (i == 0x1F6 + 2) = false ∧ (i == 0x1F6 + 3) = false := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert h1 h2; bv_decide)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := a1
    simp only [relRamS, e1, e2, e3, e4, e5, e6, Bool.cond_false]
    rfl

theorem dom_R2 : (List.range 65536).all (fun n => !(!(tabR2.at n.toUInt16).isEmpty) || dV [0xAF13, 0xAF16] n.toUInt16) = true := by
  native_decide

theorem rel_respM : RespM relApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  have n : (i == 0x3B8) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; exact ne_of_mc (a := i) (by decide) hi |>.symm
  simp only [relApply, n, Bool.cond_false, e 0x86 mc, e 0x71C mc, e i hi]

theorem done_rel {Inv : Ram → Prop} (hK : FnKeeps Inv relApply) :
    ∀ r, StSeg Inv r 0xB152 0xF7 (relApply r) 0xB155 0xF7 :=
  fun _ => fn_stage (C := fun _ => True) rel1_seg (dom_of_all dom_R1) rel_respM hK (fun _ _ _ => trivial)

theorem done_rel2 {Inv : Ram → Prop} (hK : FnKeeps Inv relApply) :
    ∀ r, StSeg Inv r 0xAF13 0xF9 (relApply r) 0xAF16 0xF9 :=
  fun _ => fn_stage (C := fun _ => True) rel2_seg (dom_of_all dom_R2) rel_respM hK (fun _ _ _ => trivial)

theorem invS_cells_rel : (invSpecs.all fun L => L.cells.all fun c => c != 0x3B8 && c != 0x3AD) = true := by
  native_decide

theorem keeps_rel : FnKeeps InvS relApply := by
  refine fnKeeps_invS fun L hL c hc => ⟨(cell_facts hL hc).1, fun x => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_rel L hL) c hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  have a1 : (c == 0x3B8) = false := by simpa using this.1
  have a2 : (c == 0x3AD) = false := by simpa using this.2
  simp only [relApply, a1, a2, Bool.cond_false]

theorem keepsP_rel : FnKeeps InvQ relApply := fnKeeps_P' keeps_rel fun x => by
  have a1 : ((0x778 : UInt16) == 0x3B8) = false := by decide
  have a2 : ((0x778 : UInt16) == 0x3AD) = false := by decide
  simp only [relApply, a1, a2, Bool.cond_false]

end Smb.Sim
