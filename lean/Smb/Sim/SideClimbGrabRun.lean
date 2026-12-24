import Smb.Data.ProofRom
import Smb.Sim.SideClimbOff

/-!
# The pieces of the fresh grab of the pole

`$DE45` on, for `$0E` = 8 at the middle 4 pixels of the pole's column: `arm_run` (`$DE2E` to `$DE56`), `kill_run` (`KillEnemies`), `award_run` (`$DE59` to `$DE88`).
They and their definitions are those of `Smb/Bound/PoleAfter*.lean`, copied: those files need the table of `Sim/RoutOneTwoBgTable`, which takes minutes.
-/
namespace Smb.Sim.SideClimb.Grab
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Abs Smb.Sim.Bgc Smb.Sim.SideClimb
open Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusSideBG
open Smb.Model.Game.BonusHead.Rom (reach_of_call)
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000

def cleared (r : Ram) (i : UInt16) : Bool :=
  (i == 15 && r 22 == 0x33) || (i == 16 && r 23 == 0x33) ||
  (i == 17 && r 24 == 0x33) || (i == 18 && r 25 == 0x33) || (i == 19 && r 26 == 0x33)

def kill (sp : UInt8) (r : Ram) : Ram := fun i =>
  bif cleared r i then 0 else bif i == 0 then 0x33
  else bif i == stackAt sp 0xFF then 0x58 else bif i == stackAt sp 0 then 0xDE else r i

def tier (y : UInt8) : UInt8 :=
  bif 144 ≤ y then 4 else bif 104 ≤ y then 3 else bif 80 ≤ y then 2 else bif 34 ≤ y then 1 else 0

def award (r : Ram) : Ram := fun i =>
  bif i == 14 then 4 else bif i == 0x10F then tier (r 0xCE)
  else bif i == 0x70F then r 0xCE else bif i == 0x713 then 0x40
  else bif i == 0xFC then 0x80 else r i

def result (sp : UInt8) (r : Ram) : Ram :=
  let q := award (kill sp r)
  snap (q 6) q

/-- `$9716`–`$9727`. -/
def kill0Code : List UInt8 :=
  smbPrg% 0x9716 18

/-- `$DE56`–`$DE58`. -/
def kill1Code : List UInt8 :=
  smbPrg% 0xDE56 3


def Next (pc : UInt16) (sp : UInt8) (ram prg : Ram) (t : Plain) : Prop :=
  Frame sp prg t ∧ t.regs.pc = pc ∧ t.ram = ram

theorem kill_run (x y sp p : UInt8) (ram prg : Ram) (cyc : UInt64)
    (h0code : CodeAt prg 0x1716 kill0Code) (h1code : CodeAt prg 0x5E56 kill1Code)
    (irq : (p &&& 4 == 0) = false) :
    Reach 0xB15D 50 ⟨⟨0xDE56,0x33,x,y,sp,p⟩,ram,prg,cyc,false⟩
      (Next 0xDE59 sp (kill sp ram) prg) := by
  intro m
  simp only [CodeAt,kill0Code,UInt16.reduceAdd] at h0code
  simp only [CodeAt,kill1Code,UInt16.reduceAdd] at h1code
  generalize hr : ((CPU.runTo (σ := Plain) 0xB15D (m + 50)).run ⟨⟨0xDE56,0x33,x,y,sp,p⟩,ram,prg,cyc,false⟩).2 = t
  sym_run hr [h0code,h1code,irq] until 56921
  all_goals
    intros
    clear h0code h1code
    subst hr
    call_fuel
    refine ⟨_,rfl,⟨rfl,rfl,?_,?_⟩,rfl,?_⟩
    all_goals
      first | rfl | assumption | (funext i; simp only [kill,cleared,stackAt] <;> fun_congr <;> bv_decide (config := { enums := false })) | (dsimp only; bv_decide)

theorem award_run (a x y sp p : UInt8) (ram prg : Ram) (cyc : UInt64)
    (code : CodeAt prg 0x5E29 climbCode) (irq : (p &&& 4 == 0) = false) :
    Reach 0xB15D 30 ⟨⟨0xDE59,a,x,y,sp,p⟩,ram,prg,cyc,false⟩
      (Next 0xDE88 sp (award ram) prg) := by
  intro m
  simp only [CodeAt,climbCode,UInt16.reduceAdd] at code
  generalize hr : ((CPU.runTo (σ := Plain) 0xB15D (m + 30)).run ⟨⟨0xDE59,a,x,y,sp,p⟩,ram,prg,cyc,false⟩).2 = t
  sym_run hr [code,irq] until 56968
  all_goals
    intros
    clear code
    subst hr
    call_fuel
    refine ⟨_,rfl,⟨rfl,rfl,?_,?_⟩,rfl,?_⟩
    all_goals
      first | rfl | assumption | (funext i; simp only [award,tier] <;> fun_congr <;> bv_decide (config := { enums := false })) | (dsimp only; bv_decide)

def arm (r : Ram) : Ram := fun i =>
  bif i == 0x723 then r 0x723 + 1 else bif i == 0x33 then 1 else r i

def Armed (sp : UInt8) (ram prg : Ram) (t : Plain) : Prop :=
  Next 0xDE56 sp (arm ram) prg t ∧ t.regs.a = 0x33

theorem arm_run (a x y sp p : UInt8) (ram prg : Ram) (cyc : UInt64)
    (code : CodeAt prg 0x5E29 climbCode) (irq : (p &&& 4 == 0) = false)
    (engine : ram 14 = 8) (marker : a = 0x24 ∨ a = 0x25) (win : 6 ≤ ram 4 ∧ ram 4 ≤ 9) :
    Reach 0xB15D 30 ⟨⟨0xDE2E,a,x,y,sp,p⟩,ram,prg,cyc,false⟩ (Armed sp ram prg) := by
  intro m
  simp only [CodeAt,climbCode,UInt16.reduceAdd] at code
  generalize hr : ((CPU.runTo (σ := Plain) 0xB15D (m + 30)).run ⟨⟨0xDE2E,a,x,y,sp,p⟩,ram,prg,cyc,false⟩).2 = t
  sym_run hr [code,irq,engine] until [56888,56918,56954]
  all_goals
    intros
    clear code
    subst hr
    first
    | call_fuel
      refine ⟨_,rfl,⟨⟨rfl,rfl,rfl,?_⟩,rfl,?_⟩,rfl⟩
      all_goals first | rfl | (dsimp only; bv_decide) | (funext i; simp only [arm] <;> bv_decide)
    | exfalso; bv_decide

end Smb.Sim.SideClimb.Grab
