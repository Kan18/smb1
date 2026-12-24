import Smb.Bound.BonusFaithDPSound
import Smb.Model.Game.BonusHeadFaith
import Smb.Model.Game.BonusEntryLink

/-! Link the current game observations to the original numerical certificate. -/
namespace Smb.Bound.BonusRoomLink
open Smb.Movement Smb.Model.Play Smb.Sim Smb.Model.Game
open Smb.Model.Game.BonusCoinLink (tR bufMapOf)
open Smb.Goal.BonusRoom Smb.Goal.BonusFaithDP Smb.Routine.BonusBG

private theorem head_collide {B : Map} {p : T} (down : Bool)
    (yp : p.yh = 1) (low : 16 ≤ p.s.y) (high : p.s.y < 207)
    (coin : coinT (tileAt B p 8 18) = true) :
    collideF B down p = BonusCoinLink.cColl (BonusCoinLink.c1 p) := by
  let q := BonusCoinLink.c1 p
  have same : q.yh = p.yh ∧ q.s.y = p.s.y ∧ q.pos = p.pos := by
    dsimp only [q,BonusCoinLink.c1]; split <;> exact ⟨rfl,rfl,rfl⟩
  have test : coinT (tileAt B (BonusCoinLink.cColl q) 8 18) = true := by
    rw [tileAt_congr B (t := p) (t' := BonusCoinLink.cColl q) same.2.2 same.2.1]; exact coin
  change (if q.yh != 1 then q else
    if (BonusCoinLink.cColl q).s.y ≥ 207 then BonusCoinLink.cColl q else
      coreF B down (BonusCoinLink.cColl q)) = _
  have hlow : 16 ≤ (BonusCoinLink.cColl q).s.y := same.2.1 ▸ low
  have hhi : ¬ 207 ≤ (BonusCoinLink.cColl q).s.y := UInt8.not_le.mpr (same.2.1 ▸ high)
  simp [same.1,yp,hhi,coreF,hlow,test,q]

/-- Under the physical head-coin precondition, the selected current game
outcome is the faithful collision and satisfies the certificate's actual
coin hypotheses. No assumption on the numerical verdict is needed here. -/
theorem head_successor (G : Fns0) {a r : Ram} (h : AgreeM a r)
    (room : BonusHead.HeadRoom a) (down : Bool) :
    let out := (BonusHead.withHead G).full.bgc r
    tR out = collideF (bufMapOf r) down (tR r) ∧
    CoinMono (bufMapOf out) (bufMapOf r) ∧ CoinGone (bufMapOf r) (tR r) (bufMapOf out) := by
  have result := BonusHead.faithful_of_agree G h room
  refine ⟨result.1.1.trans ?_,result.2⟩
  obtain ⟨mapEq,pEq⟩ := BonusCoinLink.projections_agree h
  rw [←mapEq, ←pEq]
  exact (head_collide down room.ypage room.low room.high room.coin).symm

theorem recorded_entry :
    let r := toRam (ofRam (BonusEntryLink.recorded 620))
    tR r = bonusStart ∧ RoomBuf (bufMapOf r) := by
  have h := BonusEntryLink.tas_small_entry
  refine ⟨h.1, ?_⟩
  dsimp only at h ⊢
  rw [h.2.1]
  exact ⟨bonusMap, fun _ _ _ => Or.inl rfl, fun _ _ _ => Or.inl rfl⟩

/-- On a RAM trajectory satisfying faithful motion and map observations,
a side event on its final update supplies the abstract early-exit path.
Both moving and paused updates are allowed. Each caller supplies the
map after all subsequent writes in the same handler. -/
theorem path_of_steps (r : Nat → Ram) (k : Nat)
    (step : ∀ j < k,
      (tR (r (j+1)) = tR (r j) ∧ CoinMono (bufMapOf (r (j+1))) (bufMapOf (r j))) ∨
      ∃ x, RoomStep (bufMapOf (r j)) x (tR (r j)) ∧
        tStepF (bufMapOf (r j)) x (tR (r j)) = tR (r (j+1)) ∧
        CoinMono (bufMapOf (r (j+1))) (bufMapOf (r j)) ∧
        CoinGone (bufMapOf (r j)) (Smb.Routine.BonusBufSub.preT x (tR (r j))) (bufMapOf (r (j+1))))
    (fire : ∃ x, RoomStep (bufMapOf (r k)) x (tR (r k)) ∧
        (tStepF (bufMapOf (r k)) x (tR (r k))).evt = 1) :
    FCanFire (k+1) (tR (r 0)) (bufMapOf (r 0)) := by
  induction k generalizing r with
  | zero => obtain ⟨x,h,e⟩ := fire; exact Or.inr ⟨x,h,Or.inl e⟩
  | succ k ih =>
    have later := ih (fun j => r (j+1)) (fun j hj => step (j+1) (by omega)) fire
    rcases step 0 (by omega) with ⟨eq,mono⟩ | ⟨x,h,eq,mono,gone⟩
    · exact Or.inl ⟨_,mono,eq ▸ later⟩
    · exact Or.inr ⟨x,h,Or.inr ⟨eq ▸ rfl,_,mono,gone,eq ▸ later⟩⟩

#print axioms head_successor
end Smb.Bound.BonusRoomLink
