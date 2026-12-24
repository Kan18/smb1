import Smb.Level.Play.SeeKit

/-!
# `$755` behind the enemies

The second half of the frame of `SeeKit`: he may be hit, then his place on the screen is taken and he is drawn (twice, when he throws a fireball), then the time may run out, and the loader
runs. From the call for his place on every box has a run of its own: a frame in which he was hit and one in which he was not must not be mixed, as only behind a hit he can be big.
`Area.SeeChecks` is what is run for an area.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

/-- The call of `$F12A` for him, behind the enemies. -/
def drawnJoint (A : Area) (hl : A.limitsOk = true) : Joint A := factJoint A hl 0xAF13 [[]]

section
variable {A : Area} {s0 top : Nat} (k : A.Kit s0 top) (hr : A.puts relCells = true) (hs : A.puts seeCells = true) (h : A.loadKeeps seeAll = true)
def Area.Kit.seeLoad : Joint A := loadJointIn A k.lim k.need k.fits k.loads seeAll h
def Area.Kit.seeTail : List (Station A) :=
  [(.opt, hitJoint A k.lim [9, 0xB] k.hitO, seeEnds [] struckMode), (.opt, hitJoint A k.lim [0xB] k.hitB, seeEnds [] struckMode),
    (.each, drawnJoint A k.lim, seeEnds [] openMode), (.each, relJoint A k.lim hr, seeEnds [0x3AD] openMode), (.each, seeJoint A k.lim hs, seeEnds [0x755, 0x3AD] openMode),
    (.opt, seeJoint A k.lim hs, seeEnds [0x755] openMode), (.opt, hitJoint A k.lim [0xB] k.hitB, seeEnds [0x755] openMode), (.must, k.seeLoad h, seeEnds [0x755] openMode)]
end

/-- What is run for an area. -/
structure Area.SeeChecks {A : Area} {s0 top : Nat} (k : A.Kit s0 top) : Prop where
  cool : A.casesOk stillHints 0x8100 0x8119 0xFC clockRanges stillCases = true
  hole : A.puts holeCells = true
  rel : A.puts relCells = true
  see : A.puts seeCells = true
  keeps : A.loadKeeps seeAll = true
  start : A.startOk seeWatch = true
  gate : ∃ h, A.gateOk h seeWatch = true
  head : ∃ h, A.tripOk h (some (0xAEF6, lastSee k.downs)) none seeWait (cuts2 (k.seeHead cool hole)) [gateBox stOpen] [] = true
  tail : ∃ h, A.tripOk h none none (seeEnds [] openMode) (cuts2 (k.seeTail rel see keeps)) (lastSee k.downs) [] = true

end Smb.Level.Play
