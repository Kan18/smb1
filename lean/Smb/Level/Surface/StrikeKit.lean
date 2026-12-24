import Smb.Level.Play.BounceSet
import Smb.Level.Play.HeadRun
import Smb.Level.Surface.OpenKit
import Smb.Level.Surface.SmartSizes
import Smb.Level.Surface.VoidWay

/-!
# From the start of a frame to the enemies, with a strike: stations

Four kinds of frame, as in `VoidWay`: normal control, hurt and moving, hurt while his size changes, hurt and lying. Behind his routine one more station, the strike (`Bounce.strikeJoint`). In front of it the
slots of the blocks and the first picture buffer are followed; behind it the slots again. The areas are those of `Opened`: no coin lies on this stretch, so nothing but a strike writes to that buffer.
-/
namespace Smb.Level.Surface.Strike
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Bed
open Bounce (Two slotLs steadyL Struck quietC)

/-! ## The level's numbers -/

/-- The tiles he can strike, and where they are in the block buffer: rows 0 and 7, the columns 0 and 8 to 11 of the first page. -/
def places : Cells := [(2, .set [0, 0x70]), (6, .set [0, 8, 9, 0xA, 0xB]), (7, .set [5])]
def tiles : List (List UInt8 × Cells) := [([0x51], places), ([0xC0, 0xC4], places)]

/-! ## What is followed -/

/-- The slots of the blocks, what a strike has nothing to do with, and the timer's other cells. -/
def moreL : List UInt16 := (([0, 1] : List Two).flatMap fun k => slotLs.map (Bounce.nth · k)) ++ steadyL ++ (addends ++ slots)
/-- The first buffer, and `$773`. -/
def bufL : List UInt16 := [0x300, 0x301, 0x773]
def more (m : Follow) : Follow := { m with held := m.held ++ (moreL ++ bufL) }
/-- Behind a strike. -/
def hitM : Follow := { held := moreL, loose := Void.way.loose }
/-- What stays through the strike's routine. -/
def keep : List UInt16 := saved ++ [0x0E, 0x1D, 0x57, 0xB5, 0xCE, 0xEB, 0x1F4, 0x1F5, 0x1F6, 0x1F7, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC, 0x340, 0x704, 0x70B, 0x714, 0x747, 0x74E, 0x754, 0x770, 0x772, 0x773, 0x776]
def cells : List UInt16 := Void.firsts ++ moreL

/-! ## The stations -/

structure Kit (A : Area) where
  lim : A.limitsOk = true
  tock : A.puts tockCells = true
  move : A.stretchAt frameHints [8, 0xA] [] = true
  size : A.stretchAt frameHints [0xA] [(0x70B, .set [1])] = true
  start : A.startOk cells = true
  /-- Where he is behind his routine, beside his height. -/
  bands : List Cells
  /-- The strike, or nothing where no block is in reach. -/
  blow : List (Joint A)
  blows : ∀ j ∈ blow, (∀ r : Ram, (∀ d ∈ quietC, d.2.mem (r d.1) = true) → j.need r) ∧ ∀ x y, j.eff x y → Struck x y

namespace Kit
variable {A : Area} (K : Kit A)
def with_ (ups : List Cells) : List Cells := K.bands.flatMap fun l => ups.map (· ++ l)
def strikes : List (Station A) := K.blow.map fun j => (.opt, j, hitM)
def plays : List (Station A) := (.must, pauseJoint A K.lim, more poised) :: (.gate, incJoint A K.lim K.tock, more poised) :: (.each, altJoint (moveJointAt A K.lim [8, 0xA] K.move) (K.with_ Bed.heights), more Void.way) :: K.strikes
def moves : List (Station A) := (.must, pauseJoint A K.lim, more poised) :: (.gate, tickJoint A K.lim K.tock, more poised) :: (.each, altJoint (moveJointAt A K.lim [8, 0xA] K.move) (K.with_ Bed.heights), more Void.way) :: K.strikes
def sizes : List (Station A) := (.must, pauseJoint A K.lim, more poised) :: (.gate, tickJoint A K.lim K.tock, more poised) :: (.each, altJoint (sizeJoint A K.lim [0xA] K.size) (K.with_ Rest.stands), more Void.way) :: K.strikes
def lies : List (Station A) := [(.must, pauseJoint A K.lim, more waiting), (.gate, tickJoint A K.lim K.tock, more Void.way)]

def half (_ : Kit A) (h : String) (js : List (Station A)) (m : Follow) (st : Cells) : Bool := A.tripOk h (some (0xAEF6, lastRoam)) none (more m) (cuts2 js) [gateBox st] []
def gate (_ : Kit A) (h : String) : Bool := A.gateOk h (cells ++ bufL)
end Kit

end Smb.Level.Surface.Strike
