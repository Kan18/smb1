import Smb.Level.Play.SightKit
import Smb.Level.Surface.NearKit

/-! # The first half of a frame of normal control in `near`, with `$755` -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Level.Room (lowerCases)

theorem near_sightCool : near.casesOk coolHints 0x8100 0x8119 0xFC clockRanges (lowerCases 0x785) = true := by native_decide
theorem near_sightHole : near.puts holeCells = true := by native_decide
theorem near_sightStart : near.startOk sightWatch = true := by native_decide
theorem near_sightGate : ∃ h, near.gateOk h sightWatch = true := ⟨headHints, by native_decide⟩
theorem near_sightHead : ∃ h, near.tripOk h (some (0xAEF6, lastBack nearKit.downs)) none sightWait (cuts2 (nearKit.sightHead near_sightCool near_sightHole)) [gateBox st8] [] = true :=
  ⟨headHints, by native_decide⟩

end Smb.Level.Surface
