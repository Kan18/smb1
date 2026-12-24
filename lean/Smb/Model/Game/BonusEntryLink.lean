import Smb.Model.Game.BonusRoomData
import Smb.Model.Game.BonusCoinLink
import Smb.Model.Game.Basic

/-! The small-room handover on model RAM. The projection is from
`Routine/BonusL1Head`; the loaded bytes follow `Routine/BonusL3Entry`.
Handler indices below index the recorded RAMs in `Replay.entries`. -/
namespace Smb.Model.Game.BonusEntryLink
open Smb.Movement Smb.Model.Play Smb.Exec.Game Smb.Sim Smb.Goal.BonusRoom
open Smb.Model.Game.BonusCoinLink (tR bufMapOf bufMapOf_congr)

/-- At the last entrance call the pads may have any values. The
loader supplies the pose, except for facing which PlayerRdy sets. -/
theorem ready_projection (F : Fns) (r : Ram) (j₁ j₂ : UInt8)
    (alt : r 0x752 ≠ 2) (height : ¬ r 0xCE < 0x30)
    (intro : ¬ (r 0x710 = 6 ∨ r 0x710 = 7)) :
    let input := (r.set 0x6FC j₁).set 0x6FD j₂
    ∃ out, playerEntrance F input = some out ∧ out 0x0E = 8 ∧
      tR out = { tR r with s := { (tR r).s with face := 1 } } ∧
      bufMapOf out = bufMapOf r := by
  refine ⟨playerRdy ((r.set 0x6FC j₁).set 0x6FD j₂), ?_, rfl, ?_, ?_⟩
  · simp [playerEntrance, Ram.set, alt, height, intro]
  · rfl
  · apply bufMapOf_congr
    intro a lo hi
    have bounds : a ≠ 0x758 ∧ a ≠ 0x716 ∧ a ≠ 0x752 ∧ a ≠ 0x33 ∧ a ≠ 0x0E ∧
        a ≠ 0x6FD ∧ a ≠ 0x6FC := by revert lo hi; bv_decide
    simp_all [playerRdy, Ram.set]

/-- The real loader transition is a parameter of the current game step. -/
theorem load_dispatch {E : Type} (F : FnsG E) (e : E) (r : Ram)
    (active : paused r = false) (task : r 0x772 = 0) :
    tailOutG F e r = F.o.other e r := by simp [tailOutG, active, inPlay, task]

def recorded (i : Nat) : Ram := toFn Replay.entries[i]!

/-- At the recorded last drop, any controller pair gives the search pose at
the return from PlayerEntrance, with the loaded map preserved. -/
theorem tas_ready_pads (F : Fns) (j₁ j₂ : UInt8) :
    let r := recorded 619
    ∃ out, playerEntrance F ((r.set 0x6FC j₁).set 0x6FD j₂) = some out ∧
      out 0x0E = 8 ∧ tR out = bonusStart ∧ bufMapOf out = bufMapOf r := by
  obtain ⟨out, h, eng, pose, buf⟩ := ready_projection F (recorded 619) j₁ j₂
    (by native_decide) (by native_decide) (by native_decide)
  exact ⟨out, h, eng, pose.trans (by native_decide), buf⟩

/-- Key order from PipeTransCount.loadCells. -/
private def loadKey (r : Ram) : List UInt8 :=
  [0x770,0x772,0x0E,0x73C,0x774,0x71E,0x752,0x74E].map r

/-- The first load record of PipeTransCount.pipeLoad (rank 43) is already
unavailable when read through the current Game view on the TAS itself. -/
theorem tas_first_load_key :
    loadKey (recorded 578) = [1,0,3,12,1,255,1,1] ∧
    loadKey (toRam (ofRam (recorded 578))) = [1,0,0,12,0,255,1,1] := by
  native_decide

/-- Projecting the 25 loader handler entries retains enough information to
distinguish them on this trace. Rank 42 is internal to InitializeArea. -/
theorem tas_projected_load_rows :
    ((List.range 25).map (fun k => loadKey (toRam (ofRam (recorded (578+k)))))).Nodup := by
  native_decide

/-- The first 48 recorded handlers are in the vertical-pipe countdown. The
single task-zero handler among the following 42 is charged two frames. -/
theorem tas_script_cost :
    (List.range 48).all (fun k => let r := toRam (ofRam (recorded (530+k)))
      inPlay r && r 0x0E == 3 && r 0x6DE == (48-k).toUInt8) = true ∧
    ((List.range 90).map (fun k => cost (recorded (530+k)))).sum = 91 ∧
    (List.range 90).all (fun k => recorded (530+k) 0x0E != 8) = true := by native_decide

/-- Start is an allowed input. At the start of this same script it pauses
before dispatch, leaving the countdown at 48. -/
theorem tas_start_pauses :
    let r := timersApply (pauseSt ((recorded 530).set 0x6FC 0x10))
    paused r = true ∧ r 0x6DE = 48 := by native_decide

/-- Full pose and all 416 room bytes through the current canonical view.
The phase and timer digits are reported separately from the search seed. -/
theorem tas_small_entry :
    let r := toRam (ofRam (recorded 620))
    tR r = bonusStart ∧ bufMapOf r = bonusMap ∧
      [r 0x0E,r 0x74E,r 0x754,r 0x756,r 0x77F,r 0x7F8,r 0x7F9,r 0x7FA] =
        [8,2,1,0,5,3,8,4] := by
  refine ⟨by native_decide, ?_, by native_decide⟩
  apply congrArg (fun bytes => (⟨0, ⟨bytes⟩⟩ : Map))
  native_decide

#print axioms ready_projection
#print axioms load_dispatch
#print axioms tas_ready_pads
#print axioms tas_first_load_key
#print axioms tas_projected_load_rows
#print axioms tas_script_cost
#print axioms tas_start_pauses
#print axioms tas_small_entry
end Smb.Model.Game.BonusEntryLink
