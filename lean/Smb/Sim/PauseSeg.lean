import Smb.Data.ProofRom
import Smb.Sim.RelSeg
import Smb.Model.Play.Pause
import Smb.Exec.Play.Step

/-!
# `PauseRoutine` (`$8182`), called at `$80EA` (`S = $FC`)

`pause_call` (`Plain`): from the `jsr`, the run returns to `$80ED` with RAM `pauseSt ram`: `pauseApply` and the
return address the `jsr` leaves at `$1FB`/`$1FC`. Those two bytes are below the NMI frame but above `Junk`, so the
segment's model function `pauseSt` writes them too (they are no model cell and no cell of the run invariant).
`pause_seg` (`Mach δ`): safety from a box table, the post-state through `post_of_call`. `done_pause`: the
`Hyps.pause` field; `keepsP_pause`: it keeps `InvQ`.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

def jsrPause : List UInt8 := smbPrg% 0x80EA 3
def pauseCode : List UInt8 := smbPrg% 0x8182 68

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem pause_call (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0x80EA || (0x8182 ≤ a && a ≤ 0x81C5)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hj : CodeAt prg 0x00EA jsrPause) (hC : CodeAt prg 0x0182 pauseCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0x80EA, a, x, y, 0xFC, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0x80ED, a', x', y', 0xFC, p'⟩, pauseSt ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, jsrPause, pauseCode, UInt16.reduceAdd] at hj hC
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0x80EA, a, x, y, 0xFC, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hj, hC, hI] until 0x80ED
  all_goals
    intros
    clear hj hC
    subst hrun
    subst_vars
    call_finish [pauseSt, pauseApply, pauseOn]

def textPS : String := "entry 80EA FC\nexit 80ED\ntrack 1e0 1ff\ntrack 0 f\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cPS : Config.C := Config.parse textPS
def tabPS : Table := cPS.tableWith G0 Smb.prg

def checkPS : Bool :=
  checkM Slice.rom cPS.exitFn cPS.protFn G0 tabPS && cPS.exit == [0x80ED] && cPS.prot.isEmpty &&
  entryIn G0 tabPS (topBox 0x80EA 0xFC) && allBoxes tabPS segBoxOk

theorem checkPS_ok : checkPS = true := by native_decide

theorem rom_ps : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x00EA jsrPause = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x0182 pauseCode = true := by native_decide

theorem pauseApply_out {i : UInt16} (h1 : i ≠ 0x776) (h2 : i ≠ 0x777) (h3 : i ≠ 0xFA) (r : Ram) :
    pauseApply r i = r i := by
  have e1 : (i == 0x776) = false := by simpa using h1
  have e2 : (i == 0x777) = false := by simpa using h2
  have e3 : (i == 0xFA) = false := by simpa using h3
  simp only [pauseApply, e1, e2, e3, Bool.cond_false]
  cases pauseOn r <;> cases r 0x777 != 0 <;> cases r 0x6FC &&& 0x10 == 0 <;> cases r 0x776 &&& 0x80 != 0 <;> rfl

theorem pause_seg :
    SegOk (fun c => At 0x80EA 0xFC c ∧ True) (fun a => !(tabPS.at a).isEmpty) 0x80ED
      (fun c c' => At 0x80ED 0xFC c' ∧ Agree Junk c'.p.ram (pauseSt c.p.ram) ∧ Above 0xFC c.p.ram c'.p.ram) := by
  have hk := checkPS_ok
  simp only [checkPS, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_pre (seg_of_table h1 (fun a ha => by simp [Config.C.exitFn, h2, ha])
    (fun i => by simp [Config.C.protFn, Config.inR, h3]) h4 h5 ?_) (fun _ h => h.1)
  intro δ _ t hpre k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  have hr := rom_ps
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := pause_call 0x80ED (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc hr.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2 (Nat.le_of_ble_eq_true rfl)) hI
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0x80ED (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (pauseSt t.p.ram); rw [hp]; intro _ _; rfl
  · intro i h1 h2
    show (Plan.Mach.run k t).p.ram i = _; rw [hp]
    have a1 : (i == 0x1FB) = false ∧ (i == 0x1FC) = false ∧ i ≠ 0x776 ∧ i ≠ 0x777 ∧ i ≠ 0xFA := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (revert h1 h2; bv_decide)
    obtain ⟨e1, e2, e3, e4, e5⟩ := a1
    simp only [pauseSt, e1, e2, Bool.cond_false]
    exact pauseApply_out e3 e4 e5 _

theorem dom_PS : (List.range 65536).all (fun n => !(!(tabPS.at n.toUInt16).isEmpty) || dV [0x80EA, 0x80ED] n.toUInt16) = true := by
  native_decide

theorem pauseSt_respM : RespM pauseSt := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  have h1 : (i == 0x1FB) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; exact ne_of_mc (a := i) (by decide) hi |>.symm
  have h2 : (i == 0x1FC) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; exact ne_of_mc (a := i) (by decide) hi |>.symm
  simp only [pauseSt, pauseApply, pauseOn, h1, h2, Bool.cond_false, e 0x770 (by decide), e 0x772 (by decide),
    e 0x777 (by decide), e 0x6FC (by decide), e 0x776 (by decide), e i hi]

theorem done_pause {Inv : Ram → Prop} (hK : FnKeeps Inv pauseSt) :
    ∀ r, StSeg Inv r 0x80EA 0xFC (pauseSt r) 0x80ED 0xFC :=
  fun _ => fn_stage (C := fun _ => True) pause_seg (dom_of_all dom_PS) pauseSt_respM hK (fun _ _ _ => trivial)

theorem invS_cells_pause : (invSpecs.all fun L => L.cells.all fun c =>
    c != 0x776 && c != 0x777 && c != 0xFA && c != 0x1FB && c != 0x1FC) = true := by
  native_decide

theorem keeps_pause : FnKeeps InvS pauseSt := by
  refine fnKeeps_invS fun L hL c hc => ⟨(cell_facts hL hc).1, fun x => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_pause L hL) c hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  have a1 : (c == 0x1FB) = false := by simpa using this.1.2
  have a2 : (c == 0x1FC) = false := by simpa using this.2
  simp only [pauseSt, a1, a2, Bool.cond_false]
  exact pauseApply_out this.1.1.1.1 this.1.1.1.2 this.1.1.2 x

theorem keepsP_pause : FnKeeps InvQ pauseSt := fnKeeps_P' keeps_pause fun x => by
  simp only [pauseSt, show ((0x778 : UInt16) == 0x1FB) = false by decide,
    show ((0x778 : UInt16) == 0x1FC) = false by decide, Bool.cond_false]
  exact pauseApply_out (by decide) (by decide) (by decide) x

end Smb.Sim
