import Smb.Model.Game.BonusSideCertificate

namespace Smb.Model.Game.BonusFoot
open Smb Smb.Plan Smb.Hardware Smb.Model.Play Smb.Sim Smb.Movement Smb.Model.Game.BonusCoinLink
open Smb.Model.Game.BonusHead

def actual (s : Plain) (fuel : Nat := 2000) : Plain := ((CPU.runTo 0xB15D fuel).run s).2

private theorem actual_eq (r : Ram) (a x y p : UInt8) (cyc : UInt64) (fuel : Nat) (prg : Ram) :
    actual ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,prg,cyc,false⟩ fuel = run r a x y p cyc fuel prg := rfl

private theorem entry (s : Plain) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7)
    (irq : (s.regs.p &&& 4 == 0) = false) (ok : s.bad = false)
    (image : Bgc.PrgEq s.prg BonusHead.rom) (h : Start s.ram)
    (spring : s.ram 0x70E = 0) (speed : s.ram 0x57 ≠ 128) {v : Pickup}
    (pk : predictAt s.ram = some v) : CallResult s.ram v.motion v.cell (actual s) := by
  obtain ⟨⟨addr,a,x,y,stack,p⟩,r,prg,cyc,bad⟩ := s
  dsimp only at pc sp ok
  subst addr stack bad
  rw [actual_eq]
  have velocity : (t3 (bufMapOf r) (tR r)).s.v ≠ 128 := by rw [t3_speed]; exact speed
  exact cartridge_image image r h spring velocity pk a x y p cyc irq

/-- On any first machine return to the JSR continuation, the full motion
projection and all 416 live buffer bytes agree with the selected game row. -/
theorem at_first_return {δ : Type} [Device δ] {Inv : Ram → Prop} {r : Ram} (G : Fns0)
    (t : Mach δ) (st : Stage Inv r 0xB15A 0xF7 t.core) (h : Start t.p.ram)
    (spring : t.p.ram 0x70E = 0) (speed : t.p.ram 0x57 ≠ 128) {v : Pickup}
    (pick : predictAt t.p.ram = some v) (k : Nat)
    (before : ∀ j, j < k → pcAt t j ≠ 0xB15D) (arrived : pcAt t k = 0xB15D) :
    let phys := (Mach.run k t).p.ram
    let out := (withPickups G).full.bgc r
    tR phys = tR out ∧ bufMapOf phys = bufMapOf out := by
  have image : Bgc.PrgEq t.p.prg BonusHead.rom := Bgc.prgEq_of_code st.here.code
  have ret := entry t.p st.here.pc st.here.sp (beq_eq_false_iff_ne.mpr st.here.i) st.here.bad image h spring speed pick
  have eq := post_of_call t (F := 2000) (s' := actual t.p) rfl ret.1 ret.2.1 before arrived
  have obs := ret.2.2.2
  have model := model_outcome G st.agree h spring speed pick
  dsimp only
  rw [eq]
  refine ⟨obs.1.trans model.1.symm, bufMapOf_congr ?_⟩
  intro i lo hi
  by_cases selected : i = v.cell
  · subst i; exact obs.2.1.trans model.2.1.symm
  · rw [obs.2.2 _ lo hi selected, model.2.2.1 _ lo hi selected]
    exact st.agree _ (Bgc.mcell_bb lo hi)

#print axioms at_first_return
end Smb.Model.Game.BonusFoot
