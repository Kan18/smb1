import Smb.Plan.RelModel

/-! A residual lower bound along charged relational paths. The old
Goal/BonusRoom proof used a fixed milestone and a concrete NES timeline.
This version works with any RelModel, abstract continuation and phase. -/
namespace Smb.Bound.RoomPaths
open Smb.Plan

def Budget {α : Type} (can : α → Nat → Prop) (limit : Nat) (s : α) (spent : Nat) : Prop :=
  ∀ k, can s k → limit ≤ spent + k

/-- An early step stays in the phase and pulls every abstract continuation
back across the actual edge, paying the edge's charge. The budget at the
source is available to exclude a triggering branch before proving the pullback. -/
theorem charged_prefix {M : RelModel} {start finish : M.Game} {limit n : Nat}
    {can : M.Game → Nat → Prop} {phase : M.Game → Prop}
    (init : phase start) (bound : Budget can limit start 0)
    (step : ∀ {u v : M.Game} {j c : Nat} {b : UInt8},
      PathR M start j u → Outcome.next v c ∈ M.step u b → j + c < limit →
      phase u → Budget can limit u j →
      phase v ∧ ∀ k, can v k → can u (c + k))
    (path : PathR M start n finish) (early : n < limit) :
    phase finish ∧ Budget can limit finish n := by
  induction path with
  | nil => exact ⟨init,bound⟩
  | @snoc u v j c b prev edge ih =>
    obtain ⟨p,h⟩ := ih (by omega)
    obtain ⟨q,pull⟩ := step prev edge early p h
    exact ⟨q,fun k fire => by rw [Nat.add_assoc]; exact h _ (pull k fire)⟩

#print axioms charged_prefix
end Smb.Bound.RoomPaths
