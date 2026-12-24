import Smb.Level.Play.SeeKit
import Smb.Level.Surface.NearKit

/-! # The first half of a frame of small Mario in `near`, with `$755` -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_seeCool : near.casesOk stillHints 0x8100 0x8119 0xFC clockRanges stillCases = true := by native_decide
theorem near_seeHole : near.puts holeCells = true := by native_decide
theorem near_seeStart : near.startOk seeWatch = true := by native_decide
theorem near_seeGate : ∃ h, near.gateOk h seeWatch = true := ⟨headHints, by native_decide⟩
theorem near_seeHead : ∃ h, near.tripOk h (some (0xAEF6, lastSee nearKit.downs)) none seeWait (cuts2 (nearKit.seeHead near_seeCool near_seeHole)) [gateBox stOpen] [] = true :=
  ⟨headHints ++ "track 79e\n", by native_decide⟩

end Smb.Level.Surface
