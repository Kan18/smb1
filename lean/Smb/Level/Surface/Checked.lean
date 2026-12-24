import Smb.Level.Surface.Through
import Smb.Level.Surface.WalkGate
import Smb.Level.Surface.WalkTailA
import Smb.Level.Surface.WalkTailB
import Smb.Level.Surface.WalkTailC
import Smb.Level.Surface.WalkTailD
import Smb.Level.Surface.WalkHeadA
import Smb.Level.Surface.WalkHeadB
import Smb.Level.Surface.WalkHeadC
import Smb.Level.Surface.NearGate
import Smb.Level.Surface.NearTailA
import Smb.Level.Surface.NearTailB
import Smb.Level.Surface.NearTailC
import Smb.Level.Surface.NearTailD
import Smb.Level.Surface.NearHeadA
import Smb.Level.Surface.NearHeadB
import Smb.Level.Surface.NearHeadC

/-!
# The checks of the two surface areas, together
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_checks : walk.Checks walkKit where
  start := walk_first
  gate := walk_gate
  ext := Area.routine walk_loader
  low := walk_low
  tAnim := walk_tAnim
  tSize := walk_tSize
  tStill := walk_tStill
  tBack := walk_tBack
  tOpen := walk_tOpen
  tDies := walk_tDies
  h9 := walk_h9
  hC := walk_hC
  hA := walk_hA
  growAnim := walk_growAnim
  growSize := walk_growSize
  firstAnim9 := walk_firstAnim9
  firstSize9 := walk_firstSize9
  firstAnimA := walk_firstAnimA
  firstSizeA := walk_firstSizeA
  last9 := walk_last9
  lastC := walk_lastC
  lastA := walk_lastA
  shrinkAnim := walk_shrinkAnim
  shrinkSize := walk_shrinkSize
  hurt := walk_hurt
  h8 := walk_h8
  hOpen := walk_hOpen
  hB := walk_hB

theorem near_checks : near.Checks nearKit where
  start := near_first
  gate := near_gate
  ext := Area.routine near_loader
  low := near_low
  tAnim := near_tAnim
  tSize := near_tSize
  tStill := near_tStill
  tBack := near_tBack
  tOpen := near_tOpen
  tDies := near_tDies
  h9 := near_h9
  hC := near_hC
  hA := near_hA
  growAnim := near_growAnim
  growSize := near_growSize
  firstAnim9 := near_firstAnim9
  firstSize9 := near_firstSize9
  firstAnimA := near_firstAnimA
  firstSizeA := near_firstSizeA
  last9 := near_last9
  lastC := near_lastC
  lastA := near_lastA
  shrinkAnim := near_shrinkAnim
  shrinkSize := near_shrinkSize
  hurt := near_hurt
  h8 := near_h8
  hOpen := near_hOpen
  hB := near_hB

/-- **1261 frames of play on 1-1's surface**, from any start of play at rest (`Landing.surface`, `Restart.surface`). -/
theorem surface (o : UInt8) (T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Stage Fast 0 c ∧ ¬ Down c.p.ram ∧ Clocked o 0 c.p.ram) fun q c => ∃ n, start + n ≤ q ∧ n ≤ 1261 ∧
      Clocked o n c.p.ram ∧ (n = 1261 ∧ Stage Fast 1261 c ∧ ¬ Down c.p.ram ∨ Fell n c ∨ Piped n c) := by
  simpa only [Nat.zero_add] using through walk_checks near_checks o T start 0 fast (by decide) (by decide)

#print axioms surface
end Smb.Level.Surface
