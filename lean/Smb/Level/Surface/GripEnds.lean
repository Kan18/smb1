import Smb.Level.Surface.GripKit

/-! # A frame of normal control in `last`, at any size: the cuts of the second half -/
namespace Smb.Level.Surface.Grip
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride
open Smb.Level.Surface.Halt (lastKit slideJ)

theorem last_draw : last.DrawOk := ⟨by native_decide, by native_decide⟩

/-- Something hits him: an enemy in normal control only, but a hammer at any time, on the pole too. -/
def hurtJ : Joint last := hitJoint last lastKit.lim [9, 0xA, 0xB, 0xC] lastKit.hitL
/-- The time is up. -/
def lateJ : Joint last := hitJoint last lastKit.lim [0xB] lastKit.hitB
/-- The slide is over: he has held the pole. -/
def offJ : Joint last := guardJoint slideJ 0x0E [4]
def tail : List (Station last) :=
  [(.opt, hurtJ, sightEnds [0x755]), (.opt, lateJ, sightEnds [0x755]), (.each, drawnJoint last lastKit.lim, sightEnds [0x755]),
    (.each, relJoint last lastKit.lim last_rel, sightEnds [0x755, 0x3AD]), (.each, drawJoint last last_draw, sightLast),
    (.opt, hurtJ, sightLast), (.opt, offJ, sightLast), (.opt, lateJ, sightLast), (.must, lastKit.sightLoad last_sight, sightLast)]
/-- The check of the second half for one value of `$0E` at the enemies. -/
def TailOk (e : UInt8) : Prop :=
  ∃ h, last.tripOk h none none (withMore [0x755] (lockEnds (foes [0x70B] []))) (cuts2 tail) [endG e] [] = true

end Smb.Level.Surface.Grip
