import Smb.Data.ProofRom
import Smb.Sim.SideClimbScan

/-! Adapted from old Routine/BonusSideBG.csmToPipe and
Routine/FlagWalkSkip.climbGate_reach. Routine 5 skips the fresh-grab
effects. Keep the actual register A, stack and caller RAM at each stop. -/
namespace Smb.Sim.SideClimb
open Smb Smb.Routine Smb.Symbolic Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin
open Smb.Routine.BonusSideBG
set_option linter.unusedVariables false

def GatePost (sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0xDE2E ∧ (t.regs.a = 0x24 ∨ t.regs.a = 0x25) ∧
  (∀ i : UInt16, i ≠ stackAt sp 0 → i ≠ stackAt sp 0xFF → i ≠ stackAt sp 0xFE → i ≠ stackAt sp 0xFD →
    t.ram i = ram i)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem toGate (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDD9C ≤ a && a ≤ 0xDDCE || 0xDEBD ≤ a && a ≤ 0xDEC3 || 0xDEDD ≤ a && a ≤ 0xDEE7 ||
      0xDF8B ≤ a && a ≤ 0xDFB8) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (h1code : CodeAt prg 0x5D5E sideCheckCode) (h3code : CodeAt prg 0x5EBD chkInvisibleCode)
    (h4code : CodeAt prg 0x5EDD chkJumpspringCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hI : (p &&& 4 == 0) = false)
    (hpipe : a = 0x24 ∨ a = 0x25) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 60)).run ⟨⟨0xDD9C, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ GatePost sp ram prg t := by
  have h1 := h1code; simp only [CodeAt, sideCheckCode, UInt16.reduceAdd] at h1
  have h3 := h3code; simp only [CodeAt, chkInvisibleCode, UInt16.reduceAdd] at h3
  have h4 := h4code; simp only [CodeAt, chkJumpspringCode, UInt16.reduceAdd] at h4
  have ht := htcode; simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at ht
  have htab : prg 0x5F96 = 0x24 ∧ prg 0x5F97 = 0x6D ∧ prg 0x5F98 = 0x8A ∧ prg 0x5F99 = 0xC6 := by
    have h := htcode; simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at h; simp [h]
  obtain ⟨ht0, ht1, ht2, ht3⟩ := htab
  rcases hpipe with rfl | rfl
  all_goals
    generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 60)).run ⟨⟨0xDD9C, _, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
    sym_run hrun [h1, h3, h4, ht, ht0, ht1, ht2, ht3, hI] until 56878
    all_goals
      intros
      clear h1 h3 h4 ht h1code h3code h4code htcode
      subst hrun
      (try simp only [bne] at *)
      call_fuel
      refine ⟨_, rfl, ?_⟩
      simp only [GatePost, stackAt]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i s0 s1 s2 s3 => ?_⟩
      all_goals
        (try sym_exec [bne])
        try (fun_congr; bv_decide (config := { enums := false }))
def climbCode : List UInt8 :=
  smbPrg% 0xDE29 81

/-- The sub-tile window that `HandleClimbing` accepts. -/
def inWindow (ram : UInt16 → UInt8) : Bool := 6 ≤ ram 4 && ram 4 < 10

def poleTile (a : UInt8) : Bool := a == 0x24 || a == 0x25

def Gated (sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame sp prg t ∧ t.ram = ram ∧ t.regs.pc = (bif inWindow ram then 0xDE88 else 0xDE38)

set_option maxHeartbeats 40000000 in
theorem gate (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDE2E ≤ a && a ≤ 0xDE7A || a == 0xDE88) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x5E29 climbCode) (hI : (p &&& 4 == 0) = false)
    (tile : a = 0x24 ∨ a = 0x25) (engine : ram 14 = 5) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xDE2E,a,x,y,sp,p⟩,ram,prg,cyc,false⟩).2 =
      ((CPU.runTo stop (j+m)).run t).2 ∧ Gated sp ram prg t := by
  simp only [CodeAt, climbCode, UInt16.reduceAdd] at hcode
  rcases tile with rfl|rfl
  all_goals
    generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xDE2E,_,x,y,sp,p⟩,ram,prg,cyc,false⟩).2 = f
    sym_run hrun [hcode,hI,engine] until [56888,56968]
    all_goals
      intros
      clear hcode
      subst hrun
      reach_finish [Gated,Frame,inWindow]

#print axioms gate
#print axioms toGate
end Smb.Sim.SideClimb
