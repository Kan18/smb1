import Smb.Level.Play.Frames
import Smb.Level.Play.EarlyWalk
import Smb.Level.Play.PipeHintsData

/-!
# The checks of the frames in which Mario is alive, grows, is hurt or dies

`Area.Checks` lists what is run for an area: seven heads, some of them in several cases, and six tails. The case of a head is
what is known at the pause test, `gateBox`. Nothing here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- The return addresses of the two calls that set `$0E` are kept apart behind `SetPRout`, and the page flip of the enemies'
`jmp` is no routine of its own. His size is kept apart as well: when the time runs out the game makes him small first. -/
def tailHints : String := walkHints ++ pipeHints ++ "
inline d67a
track 756
track 1f4
track 1f6
splitcr 1f4 d948 d957
splitcr 1f6 d948 d957
"

def headHints : String := walkHints ++ pipeHints ++ "
track 776
track e
track 747
track 70b
track 70d
track 6de
splitcr 776 80f0 8178
"

/-- Every cell that a head or a tail follows. -/
def allCells : List UInt16 := loading.held ++ his ++ [0x57, 0x9F, 0x433, 0x1D, 0x756, 0x0E, 0x747, 9, 0x70B, 0x70D, 0x74E, 0x6DE]

/-- The frame counter's next value is a multiple of 4, or is not. -/
def due4 (u : UInt8) : Bool := u &&& 3 == 3
def ago4 (u : UInt8) : Bool := !due4 u

/-- What is known at the pause test. -/
def st9 : Cells := [(0x0E, .set [9]), (0x747, bytes fun u => within 0xC6 0xFF u && u != 0xF9), (0x70B, .set [0])]
def stC : Cells := [(0x0E, .set [0xC]), (0x747, bytes (within 0xC2 0xFF)), (0x70B, .set [0])]
def stA : Cells := [(0x0E, .set [0xA]), (0x747, bytes (within 0xF2 0xFF)), (0x70B, .set [0])]
def stGrow (p : UInt8 → Bool) : Cells := [(0x0E, .set [9]), (0x747, bytes (within 0xC6 0xF8)), (0x70B, .set [1]), (9, bytes p)]
def stFirst (e u : UInt8) (p : UInt8 → Bool) : Cells := [(0x0E, .set [e]), (0x747, .set [u]), (0x70B, .set [0]), (9, bytes p)]
def stLast (e u : UInt8) : Cells := [(0x0E, .set [e]), (0x747, .set [u]), (0x70B, .set [0])]
def stShrink (p : UInt8 → Bool) : Cells := [(0x0E, .set [0xA]), (0x747, bytes (within 0xCA 0xF0)), (0x70B, .set [1]), (9, bytes p)]
def stHurt : Cells := [(0x0E, .set [0xA]), (0x747, bytes (within 0xCA 0xF0)), (0x70B, .set [0])]
def st8 : Cells := [(0x0E, .set [8]), (0x747, .set [0]), (0x70B, .set [0])]
def stOpen : Cells := [(0x0E, .set [8]), (0x747, .set [0]), (0x70B, .set [0]), (0x756, .set [0])]
def stB : Cells := [(0x0E, .set [0xB]), (0x756, .set [0])]

section
variable {A : Area} {s0 top : Nat}

def Area.Kit.head (_ : A.Kit s0 top) (st : Cells) (last : List Box) (m : Follow) (js : List (Station A)) : Prop :=
  ∃ h, A.tripOk h (some (0xAEF6, last)) none m (cuts2 js) [gateBox st] [] = true
def Area.Kit.tail (_ : A.Kit s0 top) (last : List Box) (m : Follow) (js : List (Station A)) : Prop :=
  ∃ h, A.tripOk h none none m (cuts2 js) last [] = true

/-- What is run for an area. -/
structure Area.Checks (k : A.Kit s0 top) : Prop where
  start : A.startOk allCells = true
  gate : ∃ h, A.gateOk h allCells = true
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!
  low : (gAt A.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true
  tAnim : k.tail (lastAnim k.downs) (foes [0x70B, 0x70D] small) k.tailAnim
  tSize : k.tail (lastSize k.downs) (foes [0x70B, 0x70D] small) k.tailSize
  tStill : k.tail (lastStill k.downs) (foes [0x70B] small) k.tailStill
  tBack : k.tail (lastBack k.downs) (foes [0x70B] []) k.tailBack
  tOpen : k.tail (lastOpen k.downs) openMode k.tailOpen
  tDies : k.tail lastDies dead k.tailDies
  h9 : k.head st9 (lastStill k.downs) waiting (k.frozen waiting)
  hC : k.head stC (lastStill k.downs) waiting (k.frozen waiting)
  hA : k.head stA (lastStill k.downs) waiting (k.frozen waiting)
  growAnim : k.head (stGrow due4) (lastAnim k.downs) waiting (k.frozen waiting)
  growSize : k.head (stGrow ago4) (lastSize k.downs) waiting (k.frozen waiting)
  firstAnim9 : k.head (stFirst 9 0xF9 due4) (lastAnim k.downs) waiting (k.frozen swelling)
  firstSize9 : k.head (stFirst 9 0xF9 ago4) (lastSize k.downs) waiting (k.frozen swelling)
  firstAnimA : k.head (stFirst 0xA 0xF1 due4) (lastAnim k.downs) waiting (k.frozen swelling)
  firstSizeA : k.head (stFirst 0xA 0xF1 ago4) (lastSize k.downs) waiting (k.frozen swelling)
  last9 : k.head (stLast 9 0xC5) (lastBack k.downs) waiting (k.frozen waking)
  lastC : k.head (stLast 0xC 0xC1) (lastBack k.downs) waiting (k.frozen waking)
  lastA : k.head (stLast 0xA 0xC9) (lastBack k.downs) waiting (k.frozen waking)
  shrinkAnim : k.head (stShrink due4) (lastAnim k.downs) waiting (k.runs k.tickJ k.sizeJ [])
  shrinkSize : k.head (stShrink ago4) (lastSize k.downs) waiting (k.runs k.tickJ k.sizeJ [])
  hurt : k.head stHurt (lastStill k.downs) waiting (k.runs k.tickJ k.moveJ [])
  h8 : k.head st8 (lastBack k.downs) waiting (k.runs k.incJ k.moveJ [])
  hOpen : k.head stOpen (lastOpen k.downs) waiting (k.runs k.incJ k.moveJ [0x756])
  hB : k.head stB lastDies dying k.dies
end
end Smb.Level.Play
