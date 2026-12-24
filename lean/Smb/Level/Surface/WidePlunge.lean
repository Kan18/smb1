import Smb.Level.OneOneFirst
import Smb.Level.Room.PlungeLeg

/-! # The bonus room takes any Mario 96 frames, for the graph (`WideGraph.lean`): `room_leg_96` in the place of `room_leg_85` -/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface

/-- **The bonus room takes any Mario at least 96 frames.** -/
theorem room_leg_96 : RoomLeg 96 := fun L T start hL =>
  (Room.room_leg_plunge L T start hL).mono (fun _ _ h => h) fun q c _ ⟨h1, h2, h3⟩ =>
    h3.imp (fun s => ⟨s.1, s.2, h1, h2⟩) fun s => ⟨by omega, fallout_of s.2⟩

#print axioms room_leg_96
end Smb.Level.Surface.Wide
