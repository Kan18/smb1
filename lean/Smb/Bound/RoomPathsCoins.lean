import Smb.Model.Game.RoomContact

/-! Adapt old Routine/BonusL2CoinStep.lean:49–79 to the buffer effects of
RoomContact. The old closure (180 modules) uses a different game interface.
coinSub_trans is unchanged. No level map is fixed in the frame lemmas. -/
namespace Smb.Bound.RoomPaths
open Smb Smb.Movement Smb.Model.Play Smb.Model.Game Smb.Sim
open Smb.Routine.BonusMapKeep (CoinSub)
open BonusCoinLink (bufMapOf cellAddr cellAddr_in tile_bufMap)

theorem coinSub_trans {a b c : Map} (ab : CoinSub a b) (bc : CoinSub b c) : CoinSub a c := by
  intro x y hy
  rcases ab x y hy with eq | ⟨coin,zero⟩
  · rw [eq]; exact bc x y hy
  · rcases bc x y hy with eq | ⟨_,gone⟩
    · exact Or.inr ⟨eq ▸ coin,zero⟩
    · rw [gone] at coin; contradiction

theorem coinSub_refl (B : Map) : CoinSub B B := fun _ _ _ => Or.inl rfl

private theorem outside (r : Ram) (c row : Nat) (hc : 32 ≤ c) :
    (bufMapOf r).tile c row = 0 := by
  unfold Map.tile
  simp only [bufMapOf,Nat.not_lt_zero,ite_false,Nat.sub_zero]
  apply getElem!_neg; simp; omega

theorem coinSub_of_clear {r out : Ram}
    (h : ∀ i, 0x500 ≤ i → i ≤ 0x69F → out i = r i ∨ coinT (r i) = true ∧ out i = 0) :
    CoinSub (bufMapOf out) (bufMapOf r) := by
  intro c row hr
  by_cases hc : c < 32
  · rw [tile_bufMap _ _ _ hc hr,tile_bufMap _ _ _ hc hr]
    obtain ⟨lo,hi⟩ := cellAddr_in c row hr
    exact h _ lo hi
  · exact Or.inl ((outside _ _ row (by omega)).trans (outside _ _ row (by omega)).symm)

theorem coinSub_effect {r out : Ram} {d : Bool} (h : RoomContact.Effect r out d) :
    CoinSub (bufMapOf out) (bufMapOf r) := by
  rcases h.buffer with ⟨_,eq⟩|⟨v,pick,_,zero,frame⟩
  · rw [eq]; exact coinSub_refl _
  · have coin := (BonusFoot.selected_coin (BonusFoot.selected pick)).1
    apply coinSub_of_clear
    intro i lo hi
    by_cases e : i = v.cell
    · subst i; exact Or.inr ⟨coin,zero⟩
    · exact Or.inl (frame i lo hi e)

theorem coinSub_head {r out : Ram} (head : BonusHead.HeadRoom r) (h : BonusHead.Cells r out) :
    CoinSub (bufMapOf out) (bufMapOf r) := by
  have coin := head.coin
  rw [BonusHead.head_tile r head] at coin
  apply coinSub_of_clear
  intro i lo hi
  rw [h.2 i (by simp [Routine.BonusHandleCoin.inBuf,lo,hi])]
  split
  · next e => subst i; exact Or.inr ⟨coin,rfl⟩
  · exact Or.inl rfl

#print axioms coinSub_effect
#print axioms coinSub_head
end Smb.Bound.RoomPaths
