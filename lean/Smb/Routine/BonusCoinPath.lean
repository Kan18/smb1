import Smb.Data.ProofRom
import Smb.Routine.Common

/-!
# Taking a coin in `PlayerBGCollision`: `ErACM`

`HandleCoinMetatile` (`$DE05`) is `jsr ErACM; inc CoinTallyFor1Ups; jmp GiveOneCoin`. `ErACM` (`$DE1C`) is
`ldy $02; lda #0; sta ($06),y; jmp RemoveCoin_Axe`: it blanks the block buffer's cell at the probe the collision
routine last read (`$06`/`$07` its column's address, `$02` its row's offset) and goes on to put a blank metatile in the
VRAM buffer.

`erACM`: from `$DE1C` to `RemoveCoin_Axe` (`$8A4D`), the one cell at `($06),$02` becomes 0 and nothing else in RAM
changes, for a cell in RAM (`erAddr ram < $800`; the block buffer is at `$500`–`$69F`).
-/

namespace Smb.Routine.BonusCoinPath
open Smb.Routine

/-- `ErACM`, `$DE1C`–`$DE24`. -/
def erCode : List UInt8 := smbPrg% 0xDE1C 9

def erRun (s : Plain) : Plain := ((CPU.runTo (σ := Plain) 0x8A4D 10).run s).2

/-- The cell `ErACM` blanks. -/
def erAddr (ram : UInt16 → UInt8) : UInt16 := ((ram 7).toUInt16 <<< 8 ||| (ram 6).toUInt16) + (ram 2).toUInt16

def ErSummary (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.regs.pc = 0x8A4D ∧ ∀ i : UInt16, t.ram i = if i == erAddr ram then 0 else ram i

set_option maxHeartbeats 4000000 in
/-- **`ErACM` blanks the probed cell** and changes nothing else in RAM. -/
theorem erACM (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hc : CodeAt prg 0x5E1C erCode) (hp : p &&& 4 ≠ 0) (ha : erAddr ram < 0x800) :
    ErSummary ram (erRun ⟨⟨0xDE1C, a, x, y, sp, p⟩, ram, prg, cyc, false⟩) := by
  simp only [CodeAt, erCode, UInt16.reduceAdd] at hc
  generalize hr : erRun ⟨⟨0xDE1C, a, x, y, sp, p⟩, ram, prg, cyc, false⟩ = f
  unfold erRun at hr
  have hI : (p &&& 4 == 0) = false := beq_false_of_ne hp
  sym_run hr [hc, hI]
  all_goals
    intros
    clear hc hI
    simp only [ErSummary, erAddr] at *
    subst_vars
    refine ⟨by bv_decide, trivial, fun i => by bv_decide⟩

/-! ## `RemoveCoin_Axe` -/

/-- `RemoveCoin_Axe`, `$8A4D`–`$8A60`. -/
def rcCode : List UInt8 :=
  smbPrg% 0x8A4D 20

/-- `PutBlockMetatile`, `$8A97`–`$8B07`. -/
def pbCode : List UInt8 :=
  smbPrg% 0x8A97 113

def rcRun (s : Plain) : Plain := ((CPU.runTo (σ := Plain) 0x8A60 80).run s).2

/-- What `RemoveCoin_Axe` may write: scratch `$00`–`$05`, the VRAM buffer's `$0340`–`$034B`, its address control
`$0773`, and the return address it pushes. -/
def rcWrites (sp : UInt8) (i : UInt16) : Bool :=
  i ≤ 5 || (0x340 ≤ i && i ≤ 0x34B) || i == 0x773 || i == (0x100 ||| sp.toUInt16) || i == (0x100 ||| (sp - 1).toUInt16)

def RcSummary (sp : UInt8) (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.regs.pc = 0x8A60 ∧ t.regs.s = sp ∧ ∀ i : UInt16, rcWrites sp i = false → t.ram i = ram i

set_option maxHeartbeats 20000000 in
/-- **`RemoveCoin_Axe` writes only the VRAM buffer, its scratch and its stack.** -/
theorem removeCoin (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hc : CodeAt prg 0x0A4D rcCode) (hpb : CodeAt prg 0x0A97 pbCode) (hp : p &&& 4 ≠ 0) :
    RcSummary sp ram (rcRun ⟨⟨0x8A4D, a, x, y, sp, p⟩, ram, prg, cyc, false⟩) := by
  simp only [CodeAt, rcCode, pbCode, UInt16.reduceAdd] at hc hpb
  generalize hr : rcRun ⟨⟨0x8A4D, a, x, y, sp, p⟩, ram, prg, cyc, false⟩ = f
  unfold rcRun at hr
  have hI : (p &&& 4 == 0) = false := beq_false_of_ne hp
  sym_run hr [hc, hpb, hI]
  all_goals
    intros
    clear hc hpb hI
    simp only [RcSummary, rcWrites] at *
    subst_vars
    refine ⟨trivial, trivial, trivial, fun i hi => ?_⟩
    revert hi
    bv_decide

end Smb.Routine.BonusCoinPath
