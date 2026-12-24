import Smb.Data.ProofRom
import Smb.Routine.Common

/-!
# The scripted pipe transitions: the ROM's counters

The three middle edges of `Smb.Goal.edges` (`.pipe → .bonus` 91, `.bonus → .side` 111 and
`.side → .exitPipe` 282) are scripted apart from the bonus room. Each scripted stretch is a
countdown that one game update advances by at most one step. This file proves the steps on
the plain machine, one routine at a time:

* `chgAreaPipe`, `ChgAreaPipe` at `$B20B`, the shared tail of `VerticalPipeEntry` (engine 3)
  and `SideExitPipeEntry` (engine 2). One call decrements `ChangeAreaTimer` (`$06DE`) by
  exactly one. Only when that reaches 0 does it start the area change (`OperMode_Task` `$0772`
  := 0, `AltEntranceControl` `$0752` := Y, `$0774` += 1). It writes nothing else.
* `entrRise`, `PlayerEntrance` at `$B069` with `AltEntranceControl` = 2 and no vine
  (`$0758` = 0): `Y` (`$CE`) goes down by exactly one. Control (`$0E` := 8) is handed over
  only when the new `Y` is below `$91`. This is the 96-frame rise out of the surface pipe.
* `sidePipeTimer`, `PipeDwnS` at `$DDCE`, the side-pipe touch: on screen page 0 it sets
  `ChangeAreaTimer` to `$A0` (160), the bonus room's side pipe. If `X`'s low nybble is 0 it
  leaves the timer as it was. Engine 8 becomes 2.
* `HandlePipeEntry` (`WarpDestination.handlePipeEntry`) already gives `$06DE` = `$30` (48)
  and engine 3 on the down pipe.

These are routine facts. That a frame runs each routine at most once, and that nothing else
in the frame writes these cells, is not proved here; `PipeTransCount` states it as the
per-frame obligation `ScriptStep`.
-/

namespace Smb.Routine.PipeTrans
open Smb.Routine

/-! ## `ChgAreaPipe` -/

/-- `$B20B`–`$B21E`: `dec ChangeAreaTimer; bne ExitCAPipe; sty AltEntranceControl;
inc DisableScreenFlag; lda #0; sta OperMode_Task; sta Sprite0HitDetectFlag; rts`. -/
def chgCode : List UInt8 :=
  smbPrg% 0xB20B 20

def chgRun (s : Plain) : Plain := ((CPU.runTo (σ := Plain) 0xB21E 20).run s).2

/-- The cells `ChgAreaPipe` can write. -/
def chgWrites (i : UInt16) : Bool := i == 0x6DE || i == 0x752 || i == 0x774 || i == 0x772 || i == 0x722

def ChgSummary (y : UInt8) (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  let z := ram 0x6DE - 1 == 0
  t.bad = false ∧ t.regs.pc = 0xB21E ∧
  t.ram 0x6DE = ram 0x6DE - 1 ∧
  t.ram 0x772 = (bif z then 0 else ram 0x772) ∧
  t.ram 0x752 = (bif z then y else ram 0x752) ∧
  t.ram 0x774 = (bif z then ram 0x774 + 1 else ram 0x774) ∧
  t.ram 0x722 = (bif z then 0 else ram 0x722)

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000 in
theorem chgAreaPipe (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hc : CodeAt prg 0x320B chgCode) (hp : p &&& 4 ≠ 0) :
    ChgSummary y ram (chgRun ⟨⟨0xB20B, a, x, y, sp, p⟩, ram, prg, cyc, false⟩) := by
  simp only [CodeAt, chgCode, UInt16.reduceAdd] at hc
  generalize hr : chgRun ⟨⟨0xB20B, a, x, y, sp, p⟩, ram, prg, cyc, false⟩ = f
  unfold chgRun at hr
  have hI : (p &&& 4 == 0) = false := beq_false_of_ne hp
  sym_run hr [hc, hI]
  all_goals
    intros
    clear hc hI
    simp only [ChgSummary] at *
    fun_congr
    bv_decide


/-! ## The rise out of the surface pipe -/

/-- `PlayerEntrance`, `$B069`–`$B0E5`. -/
def entCode : List UInt8 :=
  smbPrg% 0xB069 125

/-- `MovePlayerYAxis`, `$B200`: `clc; adc Player_Y_Position; sta Player_Y_Position; rts`. -/
def yCode : List UInt8 := smbPrg% 0xB200 6

def entRun (stop : UInt16) (s : Plain) : Plain := ((CPU.runTo (σ := Plain) stop 40).run s).2

/-- Still in the pipe: `Y` goes down by one and nothing hands over control. -/
def RiseSummary (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.regs.pc = 0xB0AB ∧ t.ram 0xCE = ram 0xCE - 1 ∧ t.ram 0x0E = ram 0x0E ∧ t.ram 0x752 = ram 0x752 ∧ t.ram 0x758 = ram 0x758

set_option maxHeartbeats 8000000 in
/-- **The rise, one update**: with `AltEntranceControl` 2 and no vine, while `Y - 1` is `$91` or more,
`PlayerEntrance` takes `Y` down by exactly one, keeps the engine routine and its own mode, and returns at `$B0AB`. -/
theorem entrRise (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hc : CodeAt prg 0x3069 entCode) (hm : CodeAt prg 0x3200 yCode) (hp : p &&& 4 ≠ 0)
    (h752 : ram 0x752 = 2) (h758 : ram 0x758 = 0) (hy : 0x91 ≤ ram 0xCE - 1) (hsp : 2 ≤ sp) :
    RiseSummary ram (entRun 0xB0AB ⟨⟨0xB069, a, x, y, sp, p⟩, ram, prg, cyc, false⟩) := by
  simp only [CodeAt, entCode, yCode, UInt16.reduceAdd] at hc hm
  generalize hr : entRun 0xB0AB ⟨⟨0xB069, a, x, y, sp, p⟩, ram, prg, cyc, false⟩ = f
  unfold entRun at hr
  have hI : (p &&& 4 == 0) = false := beq_false_of_ne hp
  sym_run hr [hc, hm, hI, h752, h758]
  all_goals
    intros
    clear hc hm hI
    simp only [RiseSummary] at *
    fun_congr
    bv_decide

/-- Out of the pipe: control. -/
def ReadySummary (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.regs.pc = 0xB0E5 ∧ t.ram 0xCE = ram 0xCE - 1 ∧ t.ram 0x0E = 8 ∧ t.ram 0x752 = 0 ∧ t.ram 0x758 = 0 ∧ t.ram 0x33 = 1

set_option maxHeartbeats 8000000 in
/-- **The rise's last update**: once `Y - 1` is below `$91`, `PlayerRdy` sets the engine routine to 8. -/
theorem entrReady (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hc : CodeAt prg 0x3069 entCode) (hm : CodeAt prg 0x3200 yCode) (hp : p &&& 4 ≠ 0)
    (h752 : ram 0x752 = 2) (h758 : ram 0x758 = 0) (hy : ram 0xCE - 1 < 0x91) (hsp : 2 ≤ sp) :
    ReadySummary ram (entRun 0xB0E5 ⟨⟨0xB069, a, x, y, sp, p⟩, ram, prg, cyc, false⟩) := by
  simp only [CodeAt, entCode, yCode, UInt16.reduceAdd] at hc hm
  generalize hr : entRun 0xB0E5 ⟨⟨0xB069, a, x, y, sp, p⟩, ram, prg, cyc, false⟩ = f
  unfold entRun at hr
  have hI : (p &&& 4 == 0) = false := beq_false_of_ne hp
  sym_run hr [hc, hm, hI, h752, h758]
  all_goals
    intros
    clear hc hm hI
    simp only [ReadySummary] at *
    fun_congr
    bv_decide

/-! ## The side pipe's timer -/

/-- `PipeDwnS`–`ChkGERtn`, `$DDCE`–`$DE02`, and `AreaChangeTimerData` at `$DE03`: `$A0`, `$34`. -/
def sideCode : List UInt8 :=
  smbPrg% 0xDDCE 55

def sideRun (s : Plain) : Plain := ((CPU.runTo (σ := Plain) 0xDDFE 30).run s).2

/-- The timer the touch leaves. -/
def sideTimer (ram : UInt16 → UInt8) : UInt8 :=
  bif ram 0x86 &&& 0x0F == 0 then ram 0x6DE else bif ram 0x71A == 0 then 0xA0 else 0x34

def SideSummary (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.regs.pc = 0xDDFE ∧ t.ram 0x6DE = sideTimer ram ∧ t.ram 0x0E = 2 ∧ t.ram 0x3C4 = ram 0x3C4 ||| 0x20

set_option maxHeartbeats 8000000 in
/-- **The side-pipe touch in normal play** (engine 8): the engine routine becomes 2 and the timer is `$A0` on
screen page 0 (the bonus room), `$34` elsewhere. If `X`'s low nybble is 0 the timer is left as it was. -/
theorem sidePipeTimer (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hc : CodeAt prg 0x5DCE sideCode) (hp : p &&& 4 ≠ 0) (h8 : ram 0x0E = 8) :
    SideSummary ram (sideRun ⟨⟨0xDDCE, a, x, y, sp, p⟩, ram, prg, cyc, false⟩) := by
  simp only [CodeAt, sideCode, UInt16.reduceAdd] at hc
  generalize hr : sideRun ⟨⟨0xDDCE, a, x, y, sp, p⟩, ram, prg, cyc, false⟩ = f
  unfold sideRun at hr
  have hI : (p &&& 4 == 0) = false := beq_false_of_ne hp
  sym_run hr [hc, hI, h8]
  all_goals
    intros
    clear hc hI
    simp only [SideSummary, sideTimer] at *
    fun_congr
    bv_decide

/-! ## The real ROM's bytes -/

def actualPrg (a : UInt16) : UInt8 := Smb.prg.get! (a &&& 0x7fff).toNat

theorem rom_chg : CodeAt actualPrg 0x320B chgCode := codeAt_of_matches _ _ _ (by native_decide)
theorem rom_ent : CodeAt actualPrg 0x3069 entCode := codeAt_of_matches _ _ _ (by native_decide)
theorem rom_y : CodeAt actualPrg 0x3200 yCode := codeAt_of_matches _ _ _ (by native_decide)
theorem rom_side : CodeAt actualPrg 0x5DCE sideCode := codeAt_of_matches _ _ _ (by native_decide)

/-- On the bonus room's page the side pipe's countdown is 160 updates, unless the touch came at a 16-pixel boundary. -/
theorem bonus_side_timer (ram : UInt16 → UInt8) (h : ram 0x71A = 0) (hx : ram 0x86 &&& 0x0F ≠ 0) :
    sideTimer ram = 0xA0 := by
  simp [sideTimer, h, hx]

end Smb.Routine.PipeTrans
