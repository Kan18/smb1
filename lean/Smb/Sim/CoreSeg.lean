import Smb.Data.ProofRom
import Smb.Sim.MsPreSeg
import Smb.Sim.Dispatch
import Smb.Exec.Play.Step

/-!
# The in-play prefix: `$8175` → `$B04A` (`S = $FB` → `$F7`), `inPlay`; the dispatch `$B04A` → `$B0E9` for `$0E` = 8

```
8175 jsr OperModeExecutionTree
8212 lda OperMode ($770 = 1); jsr JumpEngine            → GameMode     $AEDC
AEDC lda OperMode_Task ($772 = 3); jsr JumpEngine       → GameCoreRoutine $AEEA
AEEA ldx CurrentPlayer ($753); lda SavedJoypadBits,x; sta SavedJoypadBits ($6FC)
AEF3 jsr GameRoutines                                    (return $AEF5: the frame's $1F8/$1F9)
B04A lda GameEngineSubroutine ($0E); jsr JumpEngine     → GameRoutines entry $0E   (`disp8`: $0E = 8, $B0E9)
```

Nothing else runs: `GameEngine` (`ProcFireball_Bubble`, the enemy loop, …) is after `GameRoutines` returns (`$AEF6`),
and `GetPlayerColors` is reached in `GameRoutines` only from entry 0 (`Entrance_GameTimerSetup`). Writes: `$6FC` (the
copy, a change only when `$753` = 1), scratch `$04`–`$07`, the stack `$1F8`–`$1FB` (the return addresses); the dispatch
writes `$04`–`$07` and `$1F6`/`$1F7` only.
The model `coreApply` keeps `$6FC` and the frame bytes `$1FA`/`$1FB` (outside `Junk`); the rest is `Junk`.
`$753` ≤ 1 is taken from the invariant (`spec_bgcInv`), not from the model RAM.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play

def coreJsr : List UInt8 := smbPrg% 0x8175 3
def ometCode : List UInt8 := smbPrg% 0x8212 14
def gmCode : List UInt8 := smbPrg% 0xAEDC 26
def grCode : List UInt8 := smbPrg% 0xB04A 31

/-- The RAM at `$B04A`. -/
def coreRam (ram : Ram) : Ram := fun i =>
  bif i == 4 then 0xE1 else bif i == 5 then 0xAE else bif i == 6 then 0xEA else bif i == 7 then 0xAE else
  bif i == 0x1F8 then 0xF5 else bif i == 0x1F9 then 0xAE else coreApply ram i

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem core_call (stop : UInt16)
    (hstop : ∀ a : UInt16, ((0x8175 ≤ a && a ≤ 0x8177) || (0x8212 ≤ a && a ≤ 0x8217) || (0x8E04 ≤ a && a ≤ 0x8E18) ||
      (0xAEDC ≤ a && a ≤ 0xAEF5)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (h1 : CodeAt prg 0x0175 coreJsr) (h2 : CodeAt prg 0x0212 ometCode) (h3 : CodeAt prg 0x2EDC gmCode)
    (hje : CodeAt prg 0x0E04 jumpEngineCode) (hI : (p &&& 4 == 0) = false)
    (h770 : ram 0x770 = 1) (h772 : ram 0x772 = 3) (h753 : ram 0x753 = 0 ∨ ram 0x753 = 1) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 80)).run ⟨⟨0x8175, a, x, y, 0xFB, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB04A, a', x', y', 0xF7, p'⟩, coreRam ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, coreJsr, ometCode, gmCode, jumpEngineCode, UInt16.reduceAdd] at h1 h2 h3 hje
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 80)).run ⟨⟨0x8175, a, x, y, 0xFB, p⟩, ram, prg, cyc, bad⟩).2 = f
  rcases h753 with h753 | h753
  all_goals
    sym_run hrun [h1, h2, h3, hje, hI, h770, h772, h753] until 0xB04A
    all_goals
      intros
      clear h1 h2 h3 hje
      subst hrun
      call_finish [coreRam, coreApply, h753]

theorem coreRam_agree (ram : Ram) : Agree Junk (coreRam ram) (coreApply ram) := by
  intro i hi
  have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧
      (i == 0x1F8) = false ∧ (i == 0x1F9) = false := by
    simp only [Junk, not_or, not_and, UInt16.not_le] at hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert hi; bv_decide)
  obtain ⟨e1, e2, e3, e4, e7, e8⟩ := a
  simp only [coreRam, e1, e2, e3, e4, e7, e8, Bool.cond_false]

def textCore : String := "entry 8175 FB\nexit B04A\ntrack 1e0 1ff\ntrack 0 f\ntrack 770\ntrack 772\ntrack 753\ncell 770 1\ncell 772 3\ncell 753 0-1\nsplita 8E04 8E18\nsplity 8E04 8E18\nsplitcr 4 8E04 8E18\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cCore : Config.C := Config.parse textCore
def tabCore : Table := cCore.tableWith G0 Smb.prg
def entryCore : Box := { pc := 0x8175, s := 0xFB, a := .top, x := .top, y := .top, p := pI, cells := [(0x770, .set [1]), (0x772, .set [3]), (0x753, .set [0, 1])] }

def checkCore : Bool :=
  checkM Slice.rom cCore.exitFn cCore.protFn G0 tabCore && cCore.exit == [0xB04A] && cCore.prot.isEmpty &&
  entryIn G0 tabCore entryCore && allBoxes tabCore segBoxOk

theorem checkCore_ok : checkCore = true := by native_decide

theorem rom_core : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x0175 coreJsr = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x0212 ometCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x2EDC gmCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x0E04 jumpEngineCode = true := by native_decide

/-- The entry condition of the prefix on the RAM. -/
def CoreC (x : Ram) : Prop := x 0x770 = 1 ∧ x 0x772 = 3 ∧ (x 0x753 = 0 ∨ x 0x753 = 1)

set_option maxRecDepth 100000 in
theorem core_seg :
    SegOk (fun c => At 0x8175 0xFB c ∧ CoreC c.p.ram) (fun a => !(tabCore.at a).isEmpty)
      0xB04A (fun c c' => At 0xB04A 0xF7 c' ∧ Agree Junk c'.p.ram (coreApply c.p.ram) ∧ FrameOk 0xF7 c'.p.ram) := by
  have hk := checkCore_ok
  simp only [checkCore, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, e0, e1, e3⟩
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryCore, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> (try rcases e3 with e3 | e3) <;> simp [VS.mem, e0, e1, e3]
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, e0, e1, e3⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  have hr := rom_core
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := core_call 0xB04A (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc hr.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2.1 (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc hr.2.2.1 (Nat.le_of_ble_eq_true rfl))
    (codeAt_rom hc hr.2.2.2 (Nat.le_of_ble_eq_true rfl)) hI e0 e1 e3
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB04A (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram (coreApply t.p.ram); rw [hp]; exact coreRam_agree _
  · intro e he
    show (Plan.Mach.run k t).p.ram e.1 = e.2; rw [hp]
    rw [show frameS 0xF7 = [(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)] from rfl] at he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with h | h | h | h <;> (subst h; simp [coreRam, coreApply])

theorem dom_Core : (List.range 65536).all (fun n => !(!(tabCore.at n.toUInt16).isEmpty) || dV [0x8175, 0xB04A] n.toUInt16) = true := by
  native_decide

theorem core_respM : RespM coreApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  simp only [coreApply, e 0x753 mc, e 0x6FD mc, e 0x6FC mc, e i hi]

/-- `fn_stage_frm` with the invariant at entry available to the entry condition. -/
theorem fn_stage_frmI {Inv : Ram → Prop} {a b : UInt16} {s s' : UInt8} {C : Ram → Prop} {f : Ram → Ram}
    {D : UInt16 → Bool} {r : Ram}
    (h : SegOk (fun c => At a s c ∧ C c.p.ram) D b
      (fun c c' => At b s' c' ∧ Agree Junk c'.p.ram (f c.p.ram) ∧ FrameOk s' c'.p.ram))
    (hD : ∀ x, D x = true → dV [a, b] x = true) (hf : RespM f) (hK : FnKeeps Inv f)
    (hC : ∀ x, AgreeM x r → FrameOk s x → Inv x → C x) : StSeg Inv r a s (f r) b s' := by
  unfold StSeg Run
  refine seg_mono (P := Stage Inv r a s) ?_ hD (fun _ _ _ h => h)
  intro δ _ t hp k hk
  obtain ⟨hb, hg, hq⟩ := h δ t ⟨hp.here, hC _ hp.agree hp.frm hp.inv⟩ k hk
  refine ⟨hb, hg, fun e => ?_⟩
  obtain ⟨hat, hag, hfr⟩ := hq e
  exact ⟨hat, (agreeM_of_agree hag).trans (hf _ _ hp.agree), hK _ _ hp.inv hag, hfr⟩

/-- **The in-play prefix** (`Segs.core`'s former field), with `$753` ≤ 1 from the invariant. -/
theorem done_core {Inv : Ram → Prop} (h753 : ∀ x, Inv x → x 0x753 ≤ 1) (hK : FnKeeps Inv coreApply) :
    ∀ r, inPlay r = true → StSeg Inv r 0x8175 0xFB (coreApply r) 0xB04A 0xF7 := fun r hp =>
  fn_stage_frmI core_seg (dom_of_all dom_Core) core_respM hK fun x ha _ hx => by
    simp only [inPlay, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨p0, p1⟩ := hp
    have q := h753 x hx
    refine ⟨(ha 0x770 mc).trans p0, (ha 0x772 mc).trans p1, ?_⟩
    exact (by intro v hv; bv_decide : ∀ v : UInt8, v ≤ 1 → v = 0 ∨ v = 1) _ q

/-! ## The dispatch for `$0E` = 8: `$B04A` → `$B0E9` (`S = $F7`), no change on the model cells -/

/-- The RAM at `$B0E9` from `$B04A`: `JumpEngine`'s scratch and the return address it pulls. -/
def d8Ram (ram : Ram) : Ram := fun i =>
  bif i == 4 then 0x4E else bif i == 5 then 0xB0 else bif i == 6 then 0xE9 else bif i == 7 then 0xB0 else
  bif i == 0x1F6 then 0x4E else bif i == 0x1F7 then 0xB0 else ram i

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
theorem disp8_call (stop : UInt16)
    (hstop : ∀ a : UInt16, ((0x8E04 ≤ a && a ≤ 0x8E18) || (0xB04A ≤ a && a ≤ 0xB04E)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (h4 : CodeAt prg 0x304A grCode) (hje : CodeAt prg 0x0E04 jumpEngineCode) (hI : (p &&& 4 == 0) = false)
    (h0E : ram 0x0E = 8) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB0E9, a', x', y', 0xF7, p'⟩, d8Ram ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, grCode, jumpEngineCode, UInt16.reduceAdd] at h4 hje
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0xB04A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [h4, hje, hI, h0E] until 0xB0E9
  all_goals
    intros
    clear h4 hje
    subst hrun
    call_finish [d8Ram]

def textDisp8 : String := "entry B04A F7\nexit B0E9\ntrack 1e0 1ff\ntrack 0 f\ncell e 8\np 4-7 c-f 14-17 1c-1f 24-27 2c-2f 34-37 3c-3f 44-47 4c-4f 54-57 5c-5f 64-67 6c-6f 74-77 7c-7f 84-87 8c-8f 94-97 9c-9f a4-a7 ac-af b4-b7 bc-bf c4-c7 cc-cf d4-d7 dc-df e4-e7 ec-ef f4-f7 fc-ff"
def cDisp8 : Config.C := Config.parse textDisp8
def tabDisp8 : Table := cDisp8.tableWith G0 Smb.prg
def entryDisp8 : Box := { pc := 0xB04A, s := 0xF7, a := .top, x := .top, y := .top, p := pI, cells := [(0x0E, .set [8])] }

def checkDisp8 : Bool :=
  checkM Slice.rom cDisp8.exitFn cDisp8.protFn G0 tabDisp8 && cDisp8.exit == [0xB0E9] && cDisp8.prot.isEmpty &&
  entryIn G0 tabDisp8 entryDisp8 && allBoxes tabDisp8 segBoxOk

theorem checkDisp8_ok : checkDisp8 = true := by native_decide

theorem rom_disp8 : codeMatches (fun a => Slice.rom (a + 0x8000)) 0x304A grCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x0E04 jumpEngineCode = true := by native_decide

set_option maxRecDepth 100000 in
theorem disp8_seg :
    SegOk (fun c => At 0xB04A 0xF7 c ∧ c.p.ram 0x0E = 8) (fun a => !(tabDisp8.at a).isEmpty)
      0xB0E9 (fun c c' => At 0xB0E9 0xF7 c' ∧ Agree Junk c'.p.ram ((fun r => r) c.p.ram) ∧ Above 0xF7 c.p.ram c'.p.ram) := by
  have hk := checkDisp8_ok
  simp only [checkDisp8, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hk
  refine seg_of_box h1 (fun a ha => by simp [Config.C.exitFn, h2, ha]) h4 h5 ?_ ?_
  · rintro c ⟨hat, e0⟩
    refine ⟨hat.code, hat.nmiOff, ⟨hat.pc, hat.sp, rfl, rfl, rfl, pI_mem _ hat.i, hat.i, hat.bad, ?_, fun _ => rfl, ?_⟩⟩
    · intro d hd
      simp only [entryDisp8, List.mem_cons, List.mem_nil_iff, or_false] at hd
      subst hd; simp [VS.mem, e0]
    · intro i hi; simp [Config.C.protFn, Config.inR, h3] at hi
  intro δ _ t ⟨hpre, e0⟩ k hk hkk hbad hcode hnmi
  have hc : Code Slice.rom t.p := hpre.code
  have hI : (t.p.regs.p &&& 4 == 0) = false := by
    have := hpre.i; simp only [Mach.core] at this; simpa using this
  have hr := rom_disp8
  obtain ⟨j, a', x', y', p', c', he, hI'⟩ := disp8_call 0xB0E9 (by intro a h; revert h; bv_decide) 0
    t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p t.p.ram t.p.prg t.p.cyc t.p.bad
    (codeAt_rom hc hr.1 (Nat.le_of_ble_eq_true rfl)) (codeAt_rom hc hr.2 (Nat.le_of_ble_eq_true rfl)) hI e0
  rw [← plain_eta' t.p hpre.pc hpre.sp, runTo_at 0xB0E9 (j + 0) _ rfl] at he
  have hp := post_of_call t he rfl hpre.bad hk hkk
  refine ⟨⟨?_, hcode, hbad, ?_, hnmi, ?_⟩, ?_, ?_⟩
  · show (Plan.Mach.run k t).p.regs.pc = _; rw [hp]
  · show (Plan.Mach.run k t).p.regs.p &&& 4 ≠ 0; rw [hp]; simpa using hI'
  · show (Plan.Mach.run k t).p.regs.s = _; rw [hp]
  · show Agree Junk (Plan.Mach.run k t).p.ram t.p.ram; rw [hp]
    intro i hi
    have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧ (i == 0x1F6) = false ∧
        (i == 0x1F7) = false := by
      simp only [Junk, not_or, not_and, UInt16.not_le] at hi
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert hi; bv_decide)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := a
    simp only [d8Ram, e1, e2, e3, e4, e5, e6, Bool.cond_false]
  · intro i h1 h2
    show (Plan.Mach.run k t).p.ram i = _; rw [hp]
    have a : (i == 4) = false ∧ (i == 5) = false ∧ (i == 6) = false ∧ (i == 7) = false ∧ (i == 0x1F6) = false ∧
        (i == 0x1F7) = false := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert h1 h2; bv_decide)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := a
    simp only [d8Ram, e1, e2, e3, e4, e5, e6, Bool.cond_false]
    rfl

theorem dom_Disp8 : (List.range 65536).all (fun n => !(!(tabDisp8.at n.toUInt16).isEmpty) || dV [0xB04A, 0xB0E9] n.toUInt16) = true := by
  native_decide

set_option maxRecDepth 100000 in
/-- **The dispatch for `$0E` = 8** (`Hyps.disp8`): `GameRoutines` → `PlayerCtrlRoutine`, the model cells unchanged. -/
theorem done_disp8 {Inv : Ram → Prop} (hK : FnKeeps Inv (fun r => r)) :
    ∀ r, r 0x0E = 8 → StSeg Inv r 0xB04A 0xF7 r 0xB0E9 0xF7 := fun r h8 =>
  fn_stage (C := fun x => x 0x0E = 8) (f := fun r => r) disp8_seg (dom_of_all dom_Disp8) (fun _ _ h => h) hK
    (fun x ha _ => (ha 0x0E mc).trans h8)

theorem invS_cells_core : (invSpecs.all fun L => L.cells.all fun c => c != 0x6FC && c != 0x1FA && c != 0x1FB) = true := by
  native_decide

theorem keeps_core : FnKeeps InvS coreApply := by
  refine fnKeeps_invS fun L hL c hc => ⟨(cell_facts hL hc).1, fun x => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp invS_cells_core L hL) c hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  have a1 : (c == 0x6FC) = false := by simpa using this.1.1
  have a2 : (c == 0x1FA) = false := by simpa using this.1.2
  have a3 : (c == 0x1FB) = false := by simpa using this.2
  simp only [coreApply, a1, a2, a3, Bool.cond_false]

end Smb.Sim
