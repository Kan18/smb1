import Smb.Level.Pipe.Earliest
import Smb.Level.Pipe.BlankGate
import Smb.Level.Pipe.CapGate
import Smb.Level.Pipe.BlankTailA
import Smb.Level.Pipe.BlankTailB
import Smb.Level.Pipe.BlankTailC
import Smb.Level.Pipe.BlankTailD
import Smb.Level.Pipe.BlankHeadA
import Smb.Level.Pipe.BlankHeadB
import Smb.Level.Pipe.BlankHeadC
import Smb.Level.Pipe.CapTailA
import Smb.Level.Pipe.CapTailB
import Smb.Level.Pipe.CapTailC
import Smb.Level.Pipe.CapTailD
import Smb.Level.Pipe.CapHeadA
import Smb.Level.Pipe.CapHeadB
import Smb.Level.Pipe.CapHeadC

/-!
# The checks of the two areas, together, and the earliest entry into the bonus pipe
-/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem blank_checks : blank.Checks blankKit where
  start := blank_first
  gate := blank_gate
  ext := Area.routine blank_loader
  low := blank_low
  tAnim := blank_tAnim
  tSize := blank_tSize
  tStill := blank_tStill
  tBack := blank_tBack
  tOpen := blank_tOpen
  tDies := blank_tDies
  h9 := blank_h9
  hC := blank_hC
  hA := blank_hA
  growAnim := blank_growAnim
  growSize := blank_growSize
  firstAnim9 := blank_firstAnim9
  firstSize9 := blank_firstSize9
  firstAnimA := blank_firstAnimA
  firstSizeA := blank_firstSizeA
  last9 := blank_last9
  lastC := blank_lastC
  lastA := blank_lastA
  shrinkAnim := blank_shrinkAnim
  shrinkSize := blank_shrinkSize
  hurt := blank_hurt
  h8 := blank_h8
  hOpen := blank_hOpen
  hB := blank_hB

theorem cap_checks : cap.Checks capKit where
  start := cap_first
  gate := cap_gate
  ext := Area.routine cap_loader
  low := cap_low
  tAnim := cap_tAnim
  tSize := cap_tSize
  tStill := cap_tStill
  tBack := cap_tBack
  tOpen := cap_tOpen
  tDies := cap_tDies
  h9 := cap_h9
  hC := cap_hC
  hA := cap_hA
  growAnim := cap_growAnim
  growSize := cap_growSize
  firstAnim9 := cap_firstAnim9
  firstSize9 := cap_firstSize9
  firstAnimA := cap_firstAnimA
  firstSizeA := cap_firstSizeA
  last9 := cap_last9
  lastC := cap_lastC
  lastA := cap_lastA
  shrinkAnim := cap_shrinkAnim
  shrinkSize := cap_shrinkSize
  hurt := cap_hurt
  h8 := cap_h8
  hOpen := cap_hOpen
  hB := cap_hB

/-- **No input list of fewer than 563 frames from power-on gets Mario into 1-1's bonus pipe, or out of 1-1, or trips a CPU
guard**, as long as the upload buffers stay within their limits (`NoOverflow`). -/
theorem earliest : Earliest := earliest_of blank_checks cap_checks

#print axioms earliest
end Smb.Level.Pipe
