import Smb.Model.Game.BonusHeadFaith

/-! The path's motion and live buffer at the current machine boundary. -/
namespace Smb.Model.Game.BonusHead
open Smb Smb.Hardware Smb.Model.Play Smb.Sim Smb.Movement Smb.Model.Game.BonusCoinLink
open Smb.Routine.BonusHandleCoin

private theorem observed_agree {a b r out : Ram} (agree : AgreeM a r)
    (machine : Cells a b) (model : Cells r out) : tR b = tR out ∧ bufMapOf b = bufMapOf out := by
  have cell : headCell a = headCell r := by
    simp only [headCell,agree 0x86 (by decide),agree 0xCE (by decide)]
  constructor
  · rw [machine.1, model.1,(projections_agree agree).2]
  · apply bufMapOf_congr
    intro i lo hi
    have buf : inBuf i = true := by
      unfold inBuf; rw [decide_eq_true lo, decide_eq_true hi]; rfl
    have modelCell : Mcell i = true := by
      have b : (0x500 ≤ i && i ≤ 0x6A0) = true := by
        simp; exact ⟨lo,UInt16.le_trans hi (by decide)⟩
      simp [Mcell,b]
    rw [machine.2 _ buf, model.2 _ buf, cell, agree i modelCell]

def actual (s : Plain) (fuel : Nat := 760) : Plain := ((CPU.runTo 0xB15D fuel).run s).2

private theorem actual_eq (r : Ram) (a x y p : UInt8) (cyc : UInt64) (fuel : Nat) (prg : Ram) :
    actual ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,prg,cyc,false⟩ fuel = run r a x y p cyc fuel prg := rfl

private theorem at_entry (s : Plain) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7)
    (irq : (s.regs.p &&& 4 == 0) = false) (ok : s.bad = false)
    (image : Bgc.PrgEq s.prg rom) (h : HeadRoom s.ram) : Returned s.ram (actual s) := by
  obtain ⟨⟨addr,a,x,y,stack,p⟩,r,prg,cyc,bad⟩ := s
  dsimp only at pc sp ok
  subst addr stack bad
  rw [actual_eq]
  exact cartridge_image image r h a x y p cyc irq

/-- At every first machine return from this head-coin call the current model
successor agrees on the entire old movement projection and live block buffer.
The domain is imposed only on the physical RAM. -/
theorem at_first_return {δ : Type} [Plan.Device δ] {Inv : Ram → Prop} {r : Ram} (G : Fns0)
    (t : Plan.Mach δ) (st : Stage Inv r 0xB15A 0xF7 t.core) (h : HeadRoom t.p.ram) (k : Nat)
    (before : ∀ j, j < k → pcAt t j ≠ 0xB15D) (arrived : pcAt t k = 0xB15D) :
    let out := (withHead G).full.bgc r
    let phys := (Plan.Mach.run k t).p.ram
    tR phys = tR out ∧ bufMapOf phys = bufMapOf out := by
  have image : Bgc.PrgEq t.p.prg rom := Bgc.prgEq_of_code st.here.code
  have ret := at_entry t.p st.here.pc st.here.sp (beq_eq_false_iff_ne.mpr st.here.i) st.here.bad
    image h
  have eq := post_of_call t (F := 760) (s' := actual t.p) rfl ret.1 ret.2.2.1 before arrived
  dsimp only
  rw [eq]
  exact observed_agree st.agree ret.2.2.2 (faithful_of_agree G st.agree h).1

#print axioms at_first_return
end Smb.Model.Game.BonusHead
