import Smb.Sim.RunDone

/-!
# Returns across boundaries: an `rts` whose return address is the frame's

`ret_seg`s: from `At pc s` with the frame's return address at `$101+s`/`$102+s`, one `rts` to the next
boundary, RAM unchanged. Safety: a box table entered with those two stack cells known. Staged by
`fn_stage` with the identity (the frame at the shallower level is part of the deeper one).
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

theorem id_respM : RespM (fun r => r) := fun _ _ h => h
theorem id_writesM : WritesM (fun r => r) := ⟨fun _ _ _ _ _ => rfl, fun _ => rfl⟩

/-! ## `groundRet`: `rts` at `$B36C` (`S = $F5`) to `$B12E` -/

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
theorem retGR_call (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xB36C) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : prg 0x336C = 0x60) (hI : (p &&& 4 == 0) = false)
    (hlo : ram 0x1F6 = 0x2D) (hhi : ram 0x1F7 = 0xB1) :
    ∃ j p' c', ((CPU.runTo (σ := Plain) stop (m + 4)).run ⟨⟨0xB36C, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB12E, a, x, y, 0xF7, p'⟩, ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 4)).run ⟨⟨0xB36C, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI, hlo, hhi] until 0xB12E
  all_goals
    intros
    subst hrun
    call_finish []

def textGR : String := "entry B36C F5\nexit B12E\ntrack 1e0 1ff\ncell 1f6 2d\ncell 1f7 b1\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cGR : Config.C := Config.parse textGR
def tabGR : Table := cGR.tableWith G0 Smb.prg
def entryGR : Box := { pc := 0xB36C, s := 0xF5, a := .top, x := .top, y := .top, p := pI, cells := [(0x1F6, .set [0x2D]), (0x1F7, .set [0xB1])] }

def checkGR : Bool :=
  checkM Slice.rom cGR.exitFn cGR.protFn G0 tabGR && cGR.exit == [0xB12E] && cGR.prot.isEmpty &&
  entryIn G0 tabGR entryGR && allBoxes tabGR segBoxOk

theorem checkGR_ok : checkGR = true := by native_decide

theorem romGR : Slice.rom 0xB36C = 0x60 := by native_decide

theorem retGR_seg :
    SegOk (fun c => At 0xB36C 0xF5 c ∧ (c.p.ram 0x1F6 = 0x2D ∧ c.p.ram 0x1F7 = 0xB1)) (fun a => !(tabGR.at a).isEmpty)
      0xB12E (fun c c' => At 0xB12E 0xF7 c' ∧ Agree Junk c'.p.ram c.p.ram ∧ Above 0xF7 c.p.ram c'.p.ram) := by
  have hk := checkGR_ok
  simp only [checkGR, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, hlo, hhi⟩
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryGR, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl <;> simp [VS.mem, hlo, hhi]
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, hlo, hhi⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have c1 : t.p.prg 0x336C = 0x60 := by
    have := hc 0xB36C (by decide); simpa [romGR] using this
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨j, p', c', he, hI'⟩ := retGR_call 0xB12E (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad c1 hI hlo hhi
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB12E (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · intro i _; show (Plan.Mach.run k t).p.ram i = _; rw [hp]; rfl
  · intro i _ _; show (Plan.Mach.run k t).p.ram i = _; rw [hp]; rfl

theorem dom_GR : (List.range 65536).all (fun n => !(!(tabGR.at n.toUInt16).isEmpty) || dV [0xB36C, 0xB12E] n.toUInt16) = true := by
  native_decide

theorem done_groundRet {Inv : Ram → Prop} (hK : FnKeeps Inv (fun r => r)) :
    ∀ r, StSeg Inv r 0xB36C 0xF5 r 0xB12E 0xF7 :=
  fun _ => fn_stage (C := fun x => x 0x1F6 = 0x2D ∧ x 0x1F7 = 0xB1) (f := fun r => r)
    (retGR_seg) (dom_of_all dom_GR) id_respM hK
    (fun x _ hf => ⟨hf (0x1F6, 0x2D) (by decide), hf (0x1F7, 0xB1) (by decide)⟩)

/-! ## `ret`: `rts` at `$AF92` (`S = $F9`) to `$8178` -/

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
theorem retRT_call (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xAF92) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : prg 0x2F92 = 0x60) (hI : (p &&& 4 == 0) = false)
    (hlo : ram 0x1FA = 0x77) (hhi : ram 0x1FB = 0x81) :
    ∃ j p' c', ((CPU.runTo (σ := Plain) stop (m + 4)).run ⟨⟨0xAF92, a, x, y, 0xF9, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0x8178, a, x, y, 0xFB, p'⟩, ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 4)).run ⟨⟨0xAF92, a, x, y, 0xF9, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI, hlo, hhi] until 0x8178
  all_goals
    intros
    subst hrun
    call_finish []

def textRT : String := "entry AF92 F9\nexit 8178\ntrack 1e0 1ff\ncell 1fa 77\ncell 1fb 81\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cRT : Config.C := Config.parse textRT
def tabRT : Table := cRT.tableWith G0 Smb.prg
def entryRT : Box := { pc := 0xAF92, s := 0xF9, a := .top, x := .top, y := .top, p := pI, cells := [(0x1FA, .set [0x77]), (0x1FB, .set [0x81])] }

def checkRT : Bool :=
  checkM Slice.rom cRT.exitFn cRT.protFn G0 tabRT && cRT.exit == [0x8178] && cRT.prot.isEmpty &&
  entryIn G0 tabRT entryRT && allBoxes tabRT segBoxOk

theorem checkRT_ok : checkRT = true := by native_decide

theorem romRT : Slice.rom 0xAF92 = 0x60 := by native_decide

theorem retRT_seg :
    SegOk (fun c => At 0xAF92 0xF9 c ∧ (c.p.ram 0x1FA = 0x77 ∧ c.p.ram 0x1FB = 0x81)) (fun a => !(tabRT.at a).isEmpty)
      0x8178 (fun c c' => At 0x8178 0xFB c' ∧ Agree Junk c'.p.ram c.p.ram ∧ Above 0xFB c.p.ram c'.p.ram) := by
  have hk := checkRT_ok
  simp only [checkRT, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, hlo, hhi⟩
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryRT, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl <;> simp [VS.mem, hlo, hhi]
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, hlo, hhi⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have c1 : t.p.prg 0x2F92 = 0x60 := by
    have := hc 0xAF92 (by decide); simpa [romRT] using this
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨j, p', c', he, hI'⟩ := retRT_call 0x8178 (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad c1 hI hlo hhi
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0x8178 (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · intro i _; show (Plan.Mach.run k t).p.ram i = _; rw [hp]; rfl
  · intro i _ _; show (Plan.Mach.run k t).p.ram i = _; rw [hp]; rfl

theorem dom_RT : (List.range 65536).all (fun n => !(!(tabRT.at n.toUInt16).isEmpty) || dV [0xAF92, 0x8178] n.toUInt16) = true := by
  native_decide

theorem done_ret {Inv : Ram → Prop} (hK : FnKeeps Inv (fun r => r)) :
    ∀ r, StSeg Inv r 0xAF92 0xF9 r 0x8178 0xFB :=
  fun _ => fn_stage (C := fun x => x 0x1FA = 0x77 ∧ x 0x1FB = 0x81) (f := fun r => r)
    (retRT_seg) (dom_of_all dom_RT) id_respM hK
    (fun x _ hf => ⟨hf (0x1FA, 0x77) (by decide), hf (0x1FB, 0x81) (by decide)⟩)

end Smb.Sim
