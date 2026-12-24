import Smb.Bound.SpeedPlay
import Smb.Bound.BonusRoomBound
import Smb.Model.Game.RelStepCore
import Smb.Model.Play.Gfx
import Smb.Bound.LaunchTerrainStep

/-! Game-side frame lemmas for the projections used in old Goal/BonusRoom.
The tracked byte proof follows current BonusFramePause, now on canonical RAM. -/
namespace Smb.Bound.RoomPaths
open Smb Smb.Plan Smb.Model.Play Smb.Model.Game Smb.Sim Smb.Movement
open Smb.Routine.BonusHandleCoin (bonusTCells)
open Smb.Model.Game.BonusCoinLink (tR bufMapOf bufMapOf_congr)
open Smb.Model.Game.BonusFrame (withA)

def keys : List UInt16 := [0x770,0x772,0x0E,0x0A] ++ bonusTCells ++
  (List.range 416).map (fun j => (1280+j).toUInt16)

theorem buf_key {i : UInt16} (lo : 0x500 ≤ i) (hi : i ≤ 0x69F) : i ∈ keys := by
  have l := UInt16.le_iff_toNat_le.mp lo
  have u := UInt16.le_iff_toNat_le.mp hi
  change 1280 ≤ i.toNat at l
  change i.toNat ≤ 1695 at u
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨i.toNat-1280,List.mem_range.mpr (by omega),
    by rw [show 1280+(i.toNat-1280)=i.toNat by omega]; exact UInt16.ofNat_toNat⟩

def Keeps (r s : Ram) : Prop := ∀ i ∈ keys, s i = r i

theorem Keeps.obs {r s} (h : Keeps r s) : tR s = tR r ∧ bufMapOf s = bufMapOf r :=
  ⟨BonusHead.tR_congr fun i hi => h i (List.mem_append_left _ (List.mem_append_right _ hi)),
   bufMapOf_congr fun i lo hi => h i (buf_key lo hi)⟩

theorem Keeps.trans {r s t} (h : Keeps r s) (k : Keeps s t) : Keeps r t :=
  fun i hi => (k i hi).trans (h i hi)

theorem Keeps.play {r s} (h : Keeps r s) (p : inPlay r = true) : inPlay s = true := by
  rwa [inPlay,h 0x770 (by decide),h 0x772 (by decide)]

private def tracked (i : UInt16) :=
  Mcell i && !joyCell i && i != 0x41C && i != 0xD4

private theorem tracked_all : keys.all tracked = true := by native_decide

theorem canon_keeps {r : Ram} {v : Game} (eq : v.ram = canon r) (p : inPlay r = true) :
    Keeps r (toRam v) := by
  intro i hi
  have h := List.all_eq_true.mp tracked_all i hi
  simp only [tracked,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at h
  simp only [inPlay,Bool.and_eq_true,beq_iff_eq] at p
  apply toRam_eq_of_canon eq
  simp [track,p.1,p.2,h.1.1.1,h.1.1.2,h.1.2,h.2]

private def away (i : UInt16) := !([0x1FB,0x1FC,0x6FC,0x6FD,0x776,0x777,0xFA,0,
  0x7A7,0x7A8,0x7A9,0x7AA,0x7AB,0x7AC,0x7AD] : List UInt16).contains i

private theorem away_all : keys.all away = true := by native_decide

theorem pause_keeps (r : Ram) (a b : UInt8) : Keeps r (afterPause r a b) := by
  intro i hi
  have h := List.all_eq_true.mp away_all i hi
  simp [away] at h
  simp [afterPause,pauseSt,pauseApply,Ram.set,h]

theorem rot_keeps (r : Ram) : Keeps r (rotApply r) := by
  intro i hi
  have h := List.all_eq_true.mp away_all i hi
  simp [away] at h
  apply SpeedPlay.rotApply_ne <;> simp [h]

def timed (r : Ram) (a b : UInt8) := timersApply (afterPause r a b)

theorem paused_keeps {r : Ram} {a b : UInt8} (p : paused (afterPause r a b) = true) :
    Keeps r (timed r a b) := by
  refine (pause_keeps r a b).trans ?_
  unfold paused at p
  unfold timed timersApply
  simp only [p,Bool.cond_true]
  exact rot_keeps _

theorem timer_dispatch (r : Ram) (a b : UInt8) :
    paused (timed r a b) = paused (afterPause r a b) ∧
    inPlay (timed r a b) = inPlay r ∧ timed r a b 0x0E = r 0x0E := by
  have keep (q : Ram) (i : UInt16) (hi : i ∈ ([0x776,0x770,0x772,0x0E] : List UInt16)) :
      timersApply q i = q i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    unfold timersApply
    cases q 0x776 &&& 1 != 0 <;> cases q 0x747 != 0 && q 0x747 - 1 != 0 <;>
      simp only [Bool.cond_false,Bool.cond_true] <;>
      rw [SpeedPlay.rotApply_ne] <;> rcases hi with rfl|rfl|rfl|rfl <;> first | rfl | decide
  simp only [timed,paused,inPlay,keep _ 0x776 (by decide),keep _ 0x770 (by decide),
    keep _ 0x772 (by decide),keep _ 0x0E (by decide),pause_keeps r a b 0x770 (by decide),
    pause_keeps r a b 0x772 (by decide),pause_keeps r a b 0x0E (by decide),and_self]

#print axioms canon_keeps
#print axioms paused_keeps
end Smb.Bound.RoomPaths
