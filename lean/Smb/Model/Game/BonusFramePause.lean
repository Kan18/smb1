import Smb.Sim.RealHandlerPaused
import Smb.Model.Game.BonusCoinLink
import Smb.Model.Game.BonusHeadPath

namespace Smb.Model.Game.BonusFrame
open Smb Smb.Plan Smb.Model.Play Smb.Model.Game Smb.Sim Smb.Model.Game.BonusCoinLink
open Smb.Sim.RealHandler.Paused

private theorem motion_frozen : Routine.BonusHandleCoin.bonusTCells.all frozen = true := by native_decide
private theorem buffer_frozen : ∀ n : Fin 416, frozen ((1280+n.val).toUInt16) = true := by native_decide

theorem paused_return {δ} [Device δ] (t : Mach δ) (w : WideRows) {g}
    (ok : Leaf.Ok.HandlerEntryOk t.core) (hg : Abs t.core g) (hold : Hold t.p.ram)
    {k} (done : t.Done k) (clean : t.Clean k) :
    let out := (enterCore (Mach.run k t).core).p.ram
    tR out = tR t.p.ram ∧ bufMapOf out = bufMapOf t.p.ram := by
  have keep := ((handler t w ok hg hold).returned k done clean).ready.1
  refine ⟨BonusHead.tR_congr (fun i hi => keep.frame i (List.all_eq_true.mp motion_frozen i hi)),bufMapOf_congr ?_⟩
  intro i lo hi
  apply keep.frame
  have bound : i.toNat - 1280 < 416 := by
    have := UInt16.le_iff_toNat_le.mp hi; change i.toNat ≤ 1695 at this; omega
  have fr := buffer_frozen ⟨_,bound⟩
  have eq : 1280 + (i.toNat - 1280) = i.toNat := by
    have := UInt16.le_iff_toNat_le.mp lo; change 1280 ≤ i.toNat at this; omega
  simpa only [eq,UInt16.ofNat_toNat] using fr

/-- Held pause preserves even the B bit and the six unused bits of the
previous AB latch, as well as each individual linear buffer address. -/
theorem paused_bytes {δ} [Device δ] (t : Mach δ) (w : WideRows) {g}
    (ok : Leaf.Ok.HandlerEntryOk t.core) (hg : Abs t.core g) (hold : Hold t.p.ram)
    {k} (done : t.Done k) (clean : t.Clean k) :
    let out := (enterCore (Mach.run k t).core).p.ram
    out 0x0D = t.p.ram 0x0D ∧
      ∀ j : Fin 416, out (1280+j.val).toUInt16 = t.p.ram (1280+j.val).toUInt16 := by
  have keep := ((handler t w ok hg hold).returned k done clean).ready.1
  exact ⟨keep.frame _ (List.all_eq_true.mp motion_frozen _ (by decide)),fun j => keep.frame _ (buffer_frozen j)⟩

#print axioms paused_return
end Smb.Model.Game.BonusFrame
