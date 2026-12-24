import Smb.Model.Game.BonusRoomData

/-! Movement-only interface extracted from old Goal/BonusRoom. -/
namespace Smb.Goal.BonusRoom
open Smb.Movement

/-- One frame in the room, in the model: a still, or a step that fires no event. -/
def MStep (a b : T) : Prop := b = a ∨ ∃ x, b = tStep bonusMap x a ∧ b.evt = 0

/-- **The model's bound.** No model run from the entry of at most 109 frames fires the side pipe on its next one. -/
def ModelBound : Prop :=
  ∀ (g : Nat → T) (k : Nat), g 0 = bonusStart → (∀ m, m < k → MStep (g m) (g (m + 1))) → k < 110 →
    ∀ x, (tStep bonusMap x (g k)).evt ≠ 1

end Smb.Goal.BonusRoom
