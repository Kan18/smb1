import Smb.Data.ProofRom
import Smb.Sim.Table
import Smb.Sim.Move

/-!
# `PlayerMovementSubs`' dispatch (`$B33E`–`JumpEngine`), Player_State 0, 1, 2

```
B33E lda PlayerChangeSizeFlag; bne NoMoveSub      (spike: $70B = 0)
     lda Player_State; cmp #3; beq MoveSubs         (spike: not climbing)
     ldy #$18; sty ClimbSideTimer
B34E jsr JumpEngine      → OnGroundStateSub / JumpSwimSub / FallingSub / ClimbingSub
```

`JumpEngine` (`$8E04`) pulls its own return address, so the handler is entered with `S = $F5`, as the
`jsr` left it. One `Plain` theorem and one table per state (the table read `lda ($04),y` needs `Y`
exact). RAM: `ClimbSideTimer $789 := $18`, scratch `$04`–`$07` and the stack (junk).
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

/-- `$B33E`–`$B358` (with the dispatch table). -/
def dispCode : List UInt8 :=
  smbPrg% 0xB33E 27

/-- `JumpEngine`, `$8E04`–`$8E18`. -/
def jumpEngineCode : List UInt8 :=
  smbPrg% 0x8E04 21

theorem rom_disp : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x333E dispCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x0E04 jumpEngineCode = true := by native_decide

/-- RAM after the dispatch to the handler at `$B3lo`. -/
def dispRam (lo : UInt8) (ram : Ram) : Ram := fun i =>
  bif i == 7 then 0xB3 else bif i == 6 then lo else bif i == 5 then 0xB3 else bif i == 4 then 0x50 else
  bif i == 0x1F4 then 0x50 else bif i == 0x1F5 then 0xB3 else bif i == 0x789 then 0x18 else ram i

theorem dispRam_agree (lo : UInt8) (ram : Ram) : Agree Junk (dispRam lo ram) (ram.set 0x789 0x18) := by
  intro i hi
  simp only [Junk, not_or, not_and] at hi
  have h : (i == 7) = false ∧ (i == 6) = false ∧ (i == 5) = false ∧ (i == 4) = false ∧ (i == 0x1F4) = false ∧
      (i == 0x1F5) = false := by
    simp only [beq_eq_false_iff_ne]; revert hi; bv_decide
  obtain ⟨h7, h6, h5, h4, h1, h2⟩ := h
  simp only [dispRam, Ram.set, h7, h6, h5, h4, h1, h2, Bool.cond_false]
  by_cases e : i = 0x789
  · subst e; rfl
  · simp [e]

theorem dispRam_above (lo : UInt8) (ram : Ram) (i : UInt16) (h : 0x1F5 < i) (h' : i < 0x200) : dispRam lo ram i = ram i := by
  have b : (i == 7) = false ∧ (i == 6) = false ∧ (i == 5) = false ∧ (i == 4) = false ∧ (i == 0x1F4) = false ∧
      (i == 0x1F5) = false ∧ (i == 0x789) = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert h h'; bv_decide)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b
  simp only [dispRam, b1, b2, b3, b4, b5, b6, b7, Bool.cond_false]

set_option linter.unusedVariables false

theorem plain_eta' (u : Plain) {pc : UInt16} {s : UInt8} (h1 : u.regs.pc = pc) (h2 : u.regs.s = s) :
    u = ⟨⟨pc, u.regs.a, u.regs.x, u.regs.y, s, u.regs.p⟩, u.ram, u.prg, u.cyc, u.bad⟩ := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, _, _, _⟩ := u
  simp only at h1 h2
  subst h1 h2; rfl

theorem codes_disp {s : Plain} (hc : Code Slice.rom s) : CodeAt s.prg 0x333E dispCode ∧ CodeAt s.prg 0x0E04 jumpEngineCode := by
  constructor
  · have h := codeAt_of_matches _ _ _ rom_disp.1
    simp only [CodeAt, dispCode, UInt16.reduceAdd] at h ⊢
    simp (disch := decide) only [code_prg hc, UInt16.reduceAdd]
    exact h
  · have h := codeAt_of_matches _ _ _ rom_disp.2
    simp only [CodeAt, jumpEngineCode, UInt16.reduceAdd] at h ⊢
    simp (disch := decide) only [code_prg hc, UInt16.reduceAdd]
    exact h

/-! ## Player_State = 0 → `$B35A` -/

set_option maxHeartbeats 4000000 in
theorem dispOnGround_call (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xB33E ≤ a && a ≤ 0xB350 || 0x8E04 ≤ a && a ≤ 0x8E18) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x333E dispCode) (hje : CodeAt prg 0x0E04 jumpEngineCode) (hI : (p &&& 4 == 0) = false)
    (h70B : ram 0x70B = 0) (hst : ram 0x1D = 0) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB33E, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB35A, a', x', y', 0xF5, p'⟩, dispRam 0x5A ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, dispCode, jumpEngineCode, UInt16.reduceAdd] at hcode hje
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB33E, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hje, hI, h70B, hst] until 0xB35A
  all_goals
    intros
    clear hcode hje
    subst hrun
    call_finish [dispRam]

def textD0 : String := "entry B33E F5\nexit B35A\ntrack 1e0 1ff\ntrack 0 f\ntrack 1d\ntrack 70b\ncell 1d 0\ncell 70b 0\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cD0 : Config.C := Config.parse textD0
def tabD0 : Table := cD0.tableWith G0 Smb.prg
def entryD0 : Box := { pc := 0xB33E, s := 0xF5, a := .top, x := .top, y := .top, p := pI, cells := [(0x1D, .set [0]), (0x70B, .set [0])] }

def checkD0 : Bool :=
  checkM Slice.rom cD0.exitFn cD0.protFn G0 tabD0 && cD0.exit == [0xB35A] && cD0.prot.isEmpty &&
  entryIn G0 tabD0 entryD0 && allBoxes tabD0 segBoxOk

theorem checkD0_ok : checkD0 = true := by native_decide

/-- **The dispatch, state 0**, every device. -/
theorem dispOnGround_seg :
    SegOk (fun c => At 0xB33E 0xF5 c ∧ c.p.ram 0x70B = 0 ∧ c.p.ram 0x1D = 0) (fun a => !(tabD0.at a).isEmpty)
      0xB35A (fun c c' => At 0xB35A 0xF5 c' ∧ Agree Junk c'.p.ram (Ram.set c.p.ram 0x789 0x18) ∧
        Above 0xF5 c.p.ram c'.p.ram) := by
  have hk := checkD0_ok
  simp only [checkD0, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, h70B, hst⟩
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryD0, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl <;> simp [VS.mem, h70B, hst]
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, h70B, hst⟩ k hk hkk hbad hcode hnmi
  obtain ⟨c1, c2⟩ := codes_disp (s := t.p) hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := dispOnGround_call 0xB35A (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad c1 c2 hI h70B hst
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB35A (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · refine ⟨?_, ?_⟩
    · show Agree Junk (Plan.Mach.run k t).p.ram (Ram.set t.p.ram 0x789 0x18); rw [hp]; exact dispRam_agree _ _
    · intro i h1 h2
      show (Plan.Mach.run k t).p.ram i = _; rw [hp]
      exact dispRam_above _ _ i (by simpa using h1) h2

/-! ## Player_State = 1 → `$B376` -/

set_option maxHeartbeats 4000000 in
theorem dispJumpSwim_call (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xB33E ≤ a && a ≤ 0xB350 || 0x8E04 ≤ a && a ≤ 0x8E18) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x333E dispCode) (hje : CodeAt prg 0x0E04 jumpEngineCode) (hI : (p &&& 4 == 0) = false)
    (h70B : ram 0x70B = 0) (hst : ram 0x1D = 1) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB33E, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB376, a', x', y', 0xF5, p'⟩, dispRam 0x76 ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, dispCode, jumpEngineCode, UInt16.reduceAdd] at hcode hje
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB33E, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hje, hI, h70B, hst] until 0xB376
  all_goals
    intros
    clear hcode hje
    subst hrun
    call_finish [dispRam]

def textD1 : String := "entry B33E F5\nexit B376\ntrack 1e0 1ff\ntrack 0 f\ntrack 1d\ntrack 70b\ncell 1d 1\ncell 70b 0\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cD1 : Config.C := Config.parse textD1
def tabD1 : Table := cD1.tableWith G0 Smb.prg
def entryD1 : Box := { pc := 0xB33E, s := 0xF5, a := .top, x := .top, y := .top, p := pI, cells := [(0x1D, .set [1]), (0x70B, .set [0])] }

def checkD1 : Bool :=
  checkM Slice.rom cD1.exitFn cD1.protFn G0 tabD1 && cD1.exit == [0xB376] && cD1.prot.isEmpty &&
  entryIn G0 tabD1 entryD1 && allBoxes tabD1 segBoxOk

theorem checkD1_ok : checkD1 = true := by native_decide

/-- **The dispatch, state 1**, every device. -/
theorem dispJumpSwim_seg :
    SegOk (fun c => At 0xB33E 0xF5 c ∧ c.p.ram 0x70B = 0 ∧ c.p.ram 0x1D = 1) (fun a => !(tabD1.at a).isEmpty)
      0xB376 (fun c c' => At 0xB376 0xF5 c' ∧ Agree Junk c'.p.ram (Ram.set c.p.ram 0x789 0x18) ∧
        Above 0xF5 c.p.ram c'.p.ram) := by
  have hk := checkD1_ok
  simp only [checkD1, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, h70B, hst⟩
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryD1, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl <;> simp [VS.mem, h70B, hst]
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, h70B, hst⟩ k hk hkk hbad hcode hnmi
  obtain ⟨c1, c2⟩ := codes_disp (s := t.p) hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := dispJumpSwim_call 0xB376 (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad c1 c2 hI h70B hst
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB376 (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · refine ⟨?_, ?_⟩
    · show Agree Junk (Plan.Mach.run k t).p.ram (Ram.set t.p.ram 0x789 0x18); rw [hp]; exact dispRam_agree _ _
    · intro i h1 h2
      show (Plan.Mach.run k t).p.ram i = _; rw [hp]
      exact dispRam_above _ _ i (by simpa using h1) h2

/-! ## Player_State = 2 → `$B36D` -/

set_option maxHeartbeats 4000000 in
theorem dispFalling_call (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xB33E ≤ a && a ≤ 0xB350 || 0x8E04 ≤ a && a ≤ 0x8E18) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x333E dispCode) (hje : CodeAt prg 0x0E04 jumpEngineCode) (hI : (p &&& 4 == 0) = false)
    (h70B : ram 0x70B = 0) (hst : ram 0x1D = 2) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB33E, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB36D, a', x', y', 0xF5, p'⟩, dispRam 0x6D ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, dispCode, jumpEngineCode, UInt16.reduceAdd] at hcode hje
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB33E, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hje, hI, h70B, hst] until 0xB36D
  all_goals
    intros
    clear hcode hje
    subst hrun
    call_finish [dispRam]

def textD2 : String := "entry B33E F5\nexit B36D\ntrack 1e0 1ff\ntrack 0 f\ntrack 1d\ntrack 70b\ncell 1d 2\ncell 70b 0\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cD2 : Config.C := Config.parse textD2
def tabD2 : Table := cD2.tableWith G0 Smb.prg
def entryD2 : Box := { pc := 0xB33E, s := 0xF5, a := .top, x := .top, y := .top, p := pI, cells := [(0x1D, .set [2]), (0x70B, .set [0])] }

def checkD2 : Bool :=
  checkM Slice.rom cD2.exitFn cD2.protFn G0 tabD2 && cD2.exit == [0xB36D] && cD2.prot.isEmpty &&
  entryIn G0 tabD2 entryD2 && allBoxes tabD2 segBoxOk

theorem checkD2_ok : checkD2 = true := by native_decide

/-- **The dispatch, state 2**, every device. -/
theorem dispFalling_seg :
    SegOk (fun c => At 0xB33E 0xF5 c ∧ c.p.ram 0x70B = 0 ∧ c.p.ram 0x1D = 2) (fun a => !(tabD2.at a).isEmpty)
      0xB36D (fun c c' => At 0xB36D 0xF5 c' ∧ Agree Junk c'.p.ram (Ram.set c.p.ram 0x789 0x18) ∧
        Above 0xF5 c.p.ram c'.p.ram) := by
  have hk := checkD2_ok
  simp only [checkD2, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, h70B, hst⟩
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryD2, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl <;> simp [VS.mem, h70B, hst]
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, h70B, hst⟩ k hk hkk hbad hcode hnmi
  obtain ⟨c1, c2⟩ := codes_disp (s := t.p) hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := dispFalling_call 0xB36D (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad c1 c2 hI h70B hst
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB36D (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · refine ⟨?_, ?_⟩
    · show Agree Junk (Plan.Mach.run k t).p.ram (Ram.set t.p.ram 0x789 0x18); rw [hp]; exact dispRam_agree _ _
    · intro i h1 h2
      show (Plan.Mach.run k t).p.ram i = _; rw [hp]
      exact dispRam_above _ _ i (by simpa using h1) h2

end Smb.Sim
