import Smb.Bound.BonusFaithDPCheck
import Smb.Model.Game.BonusFrameLink

/-! Time to trigger the small-room side pipe from the faithful entry pose.
The numerical certificate allows any initial room buffer in its domain. -/
namespace Smb.Bound.BonusRoomLink
open Smb.Plan Smb.Movement Smb.Model.Play Smb.Model.Game
open Smb.Model.Game.BonusCoinLink (tR bufMapOf)
open Smb.Goal.BonusRoom Smb.Goal.BonusFaithDP Smb.Routine.BonusBG

theorem small_room_minimum {B : Map} (room : RoomBuf B) {n : Nat} (fire : FCanFire n bonusStart B) :
    111 ≤ n := by
  apply Nat.le_of_not_gt
  intro early
  exact faith_bound faith_search_ok B room (fCanFire_le (by omega) fire)

/-- The triggering update itself is counted. Earlier updates may be moving
or held-pause frames satisfying the machine-to-faithful frame theorem. -/
theorem frames_to_pipe {δ} [Device δ] (r : Nat → Ram) (k : Nat)
    (start : tR (r 0) = bonusStart) (room : RoomBuf (bufMapOf (r 0)))
    (frames : ∀ j < k, BonusFrame.Frame δ (r j) (r (j+1)))
    (fire : ∃ x, RoomStep (bufMapOf (r k)) x (tR (r k)) ∧
      (tStepF (bufMapOf (r k)) x (tR (r k))).evt = 1) : 111 ≤ k + 1 := by
  have path := BonusFrame.path_of_frames r k frames fire
  rw [start] at path
  exact small_room_minimum room path

theorem from_recorded_small_entry {δ} [Device δ] (r : Nat → Ram) (k : Nat)
    (initial : r 0 = toRam (ofRam (BonusEntryLink.recorded 620)))
    (frames : ∀ j < k, BonusFrame.Frame δ (r j) (r (j+1)))
    (fire : ∃ x, RoomStep (bufMapOf (r k)) x (tR (r k)) ∧
      (tStepF (bufMapOf (r k)) x (tR (r k))).evt = 1) : 111 ≤ k + 1 :=
  frames_to_pipe r k (initial ▸ recorded_entry.1) (initial ▸ recorded_entry.2) frames fire

#print axioms frames_to_pipe
end Smb.Bound.BonusRoomLink
