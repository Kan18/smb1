import Smb.Sim.RealHandlerPausedBody

namespace Smb.Sim.RealHandler.Paused
open Smb.Plan Smb.Model.Play Smb.Sim.Leaf Smb.Sim.Leaf.Ok

private theorem statusBand (v : UInt8) : (band (v.toNat : Int) 4 ≠ 0 ↔ v &&& 4 ≠ 0) := by
  apply OkInv.u8_all (P := fun v => (band (v.toNat : Int) 4 ≠ 0 ↔ v &&& 4 ≠ 0))
  native_decide

private theorem frameBand (v : UInt8) : (v &&& 0x34 = 0x24 → band (v.toNat : Int) 52 = 36) := by
  apply OkInv.u8_all (P := fun v => v &&& 0x34 = 0x24 → band (v.toNat : Int) 52 = 36)
  native_decide

theorem entryOfOk {c : Plan.Core} (ok : HandlerEntryOk c) (play : inPlay c.p.ram = true) :
    Entry (Shell c.p.ram (E₀ 52 33)) c.p.ram c := by
  have h := ok.ok.1
  simp only [okEntryB,c_hwEntry,entryRegsOf,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  refine ⟨UInt16.toNat_inj.mp (by change c.p.regs.pc.toNat = 32898; omega),UInt8.toNat_inj.mp (by change c.p.regs.s.toNat = 252; omega),ok.code,ok.bad,
    (statusBand _).mp h.2,fun _ _ => rfl, init ok.ok.2 play,OkInv.ok_committed ok.ok.2 play,
    OkInv.ok_sel ok.ok.2 play,OkInv.ok_nmi778 ok.ok.2⟩

theorem okEntry {I r c} (he : Entry I r c) (hs : ChainCase.SavedFrame c.p.ram) :
    okEntryB (entryRegsOf c) c.p.ram = true := by
  simp only [okEntryB,c_hwEntry,entryRegsOf,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,he.pc,he.sp]
  exact ⟨⟨⟨⟨⟨rfl,rfl⟩,frameBand _ hs.1⟩,by change ((c.p.ram 0x1FE).toNat : Int) = _; rw [hs.2.1]; decide⟩,
    by change ((c.p.ram 0x1FF).toNat : Int) = _; rw [hs.2.2]; decide⟩,(statusBand _).mpr he.i⟩

theorem stable_check : stablePaused.all (fun c => c.cells.all (fun a => a == 0x776 || frozen a)) = true := by native_decide

theorem stable_of_keep {dp src x} (ok : OkRam dp src) (h : Keep src x) (status : x 0x776 = src 0x776) : clausesHold stablePaused x = true := by
  have base := (okRam_iff_pausedClauses.mp ok).1
  apply List.all_eq_true.mpr
  intro c hc
  rw [c.congr (x := x) (y := src) (fun a ha => by
    have eq := List.all_eq_true.mp (List.all_eq_true.mp stable_check c hc) a ha
    simp only [Bool.or_eq_true,beq_iff_eq] at eq
    rcases eq with rfl|fr
    · exact status
    · exact h.frame _ fr)]
  exact List.all_eq_true.mp base c hc

theorem play_of_keep {src x} (hold : Hold src) (kx : Keep src x) : inPlay x = true := by
  simp [inPlay,kx.frame 0x770 (by native_decide),kx.frame 0x772 (by native_decide),hold.1,hold.2.1]

/-- Given the restored selector and normal play, the only remaining RAM
conditions are the named touched clauses. -/
theorem ram_iff_touched {dp src x} (start : OkRam dp src) (hold : Hold src) (hx : Ready src x) (status : x 0x776 = src 0x776) :
    OkRam dp x ↔ clausesHold touchedPaused x = true := by
  have p := OkInv.play_of (play_of_keep hold hx.1)
  have no : d_titleCopy x = false := by
    obtain sel|sel := hx.2.2
    all_goals change (((x 0x773).toNat : Int) == 5) = false; rw [sel]; decide
  exact ⟨fun ok => (okRam_iff_pausedClauses.mp ok).2.1,fun ht =>
    okRam_iff_pausedClauses.mpr ⟨stable_of_keep start hx.1 status,ht,by simp [c_titleWalk,no],by simp [c_demoT,p.2.2]⟩⟩

end Smb.Sim.RealHandler.Paused
