import Smb.Model.Game.RoomContactMechanics

/-! Discharge the motion and buffer part of Fallback for the existing
head/foot/side wrappers. Adapted from BonusSideStage.at_first_return and
BonusHeadStage.observed_agree. No second collision implementation. -/
namespace Smb.Model.Game.RoomContact
open Smb Smb.Sim Smb.Model.Play BonusFoot
open BonusCoinLink (bufMapOf tR)
set_option maxRecDepth 12000

/-- Observations still needed from a pickup implementation's caller frame. -/
def Caller (r out : Ram) : Prop :=
  out 0x0A = r 0x0A ∧ inPlay out = inPlay r ∧ out 0x0E = r 0x0E

theorem Fallback.narrow (G : Fns0) {r : Ram} (ok : bgcOk r = true) : Fallback G r := by
  intro off
  rw [ok] at off
  contradiction

private theorem of_full {G : Fns0} {r : Ram}
    (caller : Caller r (G.full.bgc r))
    (mv : tR (G.full.bgc r) = tR (BonusHead.applyHead r 2000))
    (map : bufMapOf (G.full.bgc r) = bufMapOf (BonusHead.applyHead r 2000)) :
    Fallback G r := by
  intro off
  have eq : G.full.bgc r = G.bgc r := by
    simp only [Fns0.full,Exec.Play.bgcOk_eq,off,Bool.false_eq_true,ite_false]
  rw [eq] at mv map caller
  exact ⟨mv,map,caller⟩

theorem Fallback.head (G : Fns0) {r : Ram} (h : BonusHead.HeadRoom r)
    (caller : Caller r ((withPickups (BonusHead.withHead G)).full.bgc r)) :
    Fallback (withPickups (BonusHead.withHead G)) r := by
  have eq := head_priority (BonusHead.withHead G) (show AgreeM r r from fun _ _ => rfl) h
  have model := (BonusHead.faithful G r h).1
  have cart := extend_cells 760 1240 (BonusHead.cartridge r h 0 0 0 0x24 0 (by decide))
  apply of_full caller
  · rw [eq]; exact model.1.trans cart.1.symm
  · rw [eq]
    apply BonusCoinLink.bufMapOf_congr
    intro i l u
    have b : Routine.BonusHandleCoin.inBuf i = true := by
      simp only [Routine.BonusHandleCoin.inBuf,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨l,u⟩
    exact (model.2 i b).trans (cart.2 i b).symm

private theorem result_apply (r : Ram) (v : Pickup) (fuel : Nat)
    (post : CallResult r v.motion v.cell (BonusHead.run r 0 0 0 0x24 0 fuel)) :
    Result r v.motion v.cell (BonusHead.applyHead r fuel) := post.2.2.2

theorem Fallback.pickup (G : Fns0) {r : Ram} (h : Start r)
    (spring : r 0x70E = 0) (speed : r 0x57 ≠ 128) {v : Pickup} (pk : predictAt r = some v)
    (caller : Caller r ((withPickups G).full.bgc r)) :
    Fallback (withPickups G) r := by
  have model := model_outcome G (show AgreeM r r from fun _ _ => rfl) h spring speed pk
  have vel : (t3 (bufMapOf r) (tR r)).s.v ≠ 128 := by rw [t3_speed]; exact speed
  have cart := result_apply r v 2000 (BonusFoot.cartridge r h spring vel pk 0 0 0 0x24 0 (by decide))
  apply of_full caller (model.1.trans cart.1.symm)
  apply BonusCoinLink.bufMapOf_congr
  intro i l u
  by_cases e : i = v.cell
  · subst i; exact model.2.1.trans cart.2.1.symm
  · exact (model.2.2.1 i l u e).trans (cart.2.2 i l u e).symm

#print axioms Fallback.narrow
#print axioms Fallback.head
#print axioms Fallback.pickup
end Smb.Model.Game.RoomContact
