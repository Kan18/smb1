import Smb.Level.Room.WalkStep

/-!
# The block buffer stays the bonus room's

`RoomBuf` (the room's map less some coins, with bricks bouncing) is kept when only coins go.
-/
namespace Smb.Level.Room
open Smb Smb.Movement
open Smb.Routine.BonusMapKeep (CoinSub bonusMap_oob)
open Smb.Routine.BonusBufSub (Bounce Bnc)
open Smb.Goal.BonusFaithDP (RoomBuf)
open Smb.Goal.BonusRoom (bonusMap)
open Smb.Model.Game.BonusCoinLink (bufMapOf)

/-- The map of 32 columns with the tiles `f`. -/
def mapOf (f : Nat → Nat → UInt8) : Map := ⟨0, ⟨((List.range 416).map fun k => f (k / 13) (k % 13)).toArray⟩⟩

theorem mapOf_tile (f : Nat → Nat → UInt8) {c r : Nat} (hc : c < 32) (hr : r < 13) : (mapOf f).tile c r = f c r := by
  unfold Map.tile mapOf
  simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero]
  have hi : c * 13 + r < 416 := by omega
  show (((List.range 416).map fun k => f (k / 13) (k % 13)).toArray)[c * 13 + r]! = _
  rw [getElem!_pos _ _ (by simp; omega)]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
  congr 1 <;> omega

theorem mapOf_outside (f : Nat → Nat → UInt8) {c : Nat} (r : Nat) (hc : 32 ≤ c) : (mapOf f).tile c r = 0 := by
  unfold Map.tile mapOf
  simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero]
  apply getElem!_neg; simp; omega

theorem roomBuf_sub {r r' : Ram} (h : RoomBuf (bufMapOf r)) (s : CoinSub (bufMapOf r') (bufMapOf r)) : RoomBuf (bufMapOf r') := by
  obtain ⟨m, b, k⟩ := h
  refine ⟨mapOf fun c row => if (bufMapOf r').tile c row = (bufMapOf r).tile c row then m.tile c row else 0, fun c row hr => ?_, fun c row hr => ?_⟩
  · by_cases hc : c < 32
    · rw [mapOf_tile _ hc hr]
      split
      · rename_i e; rw [e]; exact b c row hr
      · rename_i e; exact .inl ((s c row hr).resolve_left e).2
    · rw [mapOf_outside _ _ (by omega), show (bufMapOf r').tile c row = 0 from mapOf_outside (fun a b => r' (Model.Game.BonusCoinLink.cellAddr a b)) _ (by omega)]
      exact .inl rfl
  · by_cases hc : c < 32
    · rw [mapOf_tile _ hc hr]
      split
      · exact k c row hr
      · rename_i e
        have coin := ((s c row hr).resolve_left e).1
        have same : (bufMapOf r).tile c row = m.tile c row := by
          rcases b c row hr with e | ⟨_, e⟩
          · exact e
          · rw [e] at coin; exact absurd coin (by decide)
        rw [same] at coin
        rcases k c row hr with e | ⟨_, z⟩
        · exact .inr ⟨e ▸ coin, rfl⟩
        · rw [z] at coin; exact absurd coin (by decide)
    · rw [mapOf_outside _ _ (by omega), bonusMap_oob _ _ (by omega) hr]
      exact .inl rfl

#print axioms roomBuf_sub
end Smb.Level.Room
