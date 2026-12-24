import Smb.Level.Surface.OpenKit
import Smb.Level.Surface.BedCellsHolds
import Smb.Level.Surface.SmartSizes
import Smb.Level.Surface.VoidKit

/-!
# From the start of a frame to the enemies, with the two slots of hit blocks: areas and stations

`soonV`, `lastV`: the sheets of `Opened`, with the cells `emptied`, and of each slot: it is at rest, or it holds one of the blocks in row 7 of the columns 168 to 171 (relations 8 and 9). So no tile is put
back into column 192. Only the first half of a frame is checked here, by what he does: normal control, hurt and moving, hurt while his size changes, hurt and lying. The second half is that of `void` for all of them.
-/
namespace Smb.Level.Surface.Void
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed

/-! ## The areas -/

/-- The low bytes of the blocks' columns. -/
def blockCols : List Nat := [8, 9, 0xA, 0xB]
/-- A slot at rest; one of the blocks in row 7. -/
def wayCases : List (List Nat × List Nat × List Nat × List Nat) := [([0], [0], [0, 0x70], Open.columns), (states, [0, 1], [0x70], blockCols)]
def waySlots : String := String.join (wayCases.map (row 8 0x26 0x3EC 0x3E4 0x3E6)) ++ String.join (wayCases.map (row 9 0x27 0x3ED 0x3E5 0x3E7))
/-- Empty at all times, beside what `Opened` says: rows 0 and 7 of column 192, and row 0 over the blocks. -/
def emptied : List Nat := [0x500, 0x508, 0x509, 0x50A, 0x50B, 0x570]
def without (S : Sheet) : Sheet := { S with bounds := S.bounds.map fun d => if d.1 ∈ emptied then (d.1, [0]) else d }
def soonS : Sheet := without Open.soonSheet
def lastS : Sheet := without Open.lastSheet
/-- Without the slots. -/
def soonD : Area := entriesFor (.ofText (noEnd (soonS.text lastText))) [Map.part1, Map.part2]
def lastD : Area := entriesFor (.ofText (noEnd (lastS.text lastText))) [tail1, tail2]
def soonB : Area := .ofText (noEnd (soonS.text lastText) ++ waySlots)
def lastB : Area := .ofText (noEnd (lastS.text lastText) ++ waySlots)
def soonV : Area := entriesFor soonB [Map.part1, Map.part2]
def lastV : Area := entriesFor lastB [tail1, tail2]

theorem without_holds {S : Sheet} {r : Ram} (h : S.Holds r) (z : ∀ a ∈ emptied, r a.toUInt16 = 0) : (without S).Holds r := by
  obtain ⟨e, i, hi, k⟩ := h
  refine ⟨fun d hd => ?_, i, hi, k⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (show b ∈ S.bounds.map _ from hb)
  by_cases g : u.1 ∈ emptied
  · simp only [ite_eq_left g, VS.mem, List.map_cons, List.map_nil]
    rw [z _ g]; decide
  · simp only [ite_eq_right g]
    exact e _ (List.mem_map.2 ⟨u, hu, rfl⟩)

/-! ## The stations -/

/-- What the frames before his routine hold, and what the second half wants. -/
def firsts : List UInt16 := poisedCells
structure Ways (A : Area) where
  lim : A.limitsOk = true
  tock : A.puts tockCells = true
  move : A.stretchAt frameHints [8, 0xA] [] = true
  size : A.stretchAt frameHints [0xA] [(0x70B, .set [1])] = true
  start : A.startOk firsts = true
  /-- Where he is behind his routine, beside his height. -/
  bands : List Cells

namespace Ways
variable {A : Area} (K : Ways A)
def with_ (ups : List Cells) : List Cells := K.bands.flatMap fun l => ups.map (· ++ l)
/-- Normal control. -/
def plays : List (Station A) := [(.must, pauseJoint A K.lim, poised), (.gate, incJoint A K.lim K.tock, poised), (.each, altJoint (moveJointAt A K.lim [8, 0xA] K.move) (K.with_ Bed.heights), way)]
/-- Hurt, and his routine runs. -/
def moves : List (Station A) := [(.must, pauseJoint A K.lim, poised), (.gate, tickJoint A K.lim K.tock, poised), (.each, altJoint (moveJointAt A K.lim [8, 0xA] K.move) (K.with_ Bed.heights), way)]
/-- Hurt, and his size changes. -/
def sizes : List (Station A) := [(.must, pauseJoint A K.lim, poised), (.gate, tickJoint A K.lim K.tock, poised), (.each, altJoint (sizeJoint A K.lim [0xA] K.size) (K.with_ Rest.stands), way)]
/-- Hurt, and he does not move. -/
def lies : List (Station A) := [(.must, pauseJoint A K.lim, waiting), (.gate, tickJoint A K.lim K.tock, way)]
def lain : List (UInt8 × UInt8 × UInt8) := [(0xA, 0xF1, 0xFF), (0xA, 0xC9, 0xC9)]

def half (_ : Ways A) (h : String) (js : List (Station A)) (m : Follow) (st : Cells) : Bool := A.tripOk h (some (0xAEF6, lastRoam)) none m (cuts2 js) [gateBox st] []
def gate (_ : Ways A) (h : String) : Bool := A.gateOk h firsts
end Ways

def soonK : Ways soonV := ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, [[]]⟩
def lastK : Ways lastV := ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, bandsOf Open.places⟩

/-! ## Hints -/

def wayHints : String := Open.headOf ++ slotHints
def hurtHints : String := nearHints ++ bedHints ++ Map.calmHints ++ Open.columnHints ++ slotHints

end Smb.Level.Surface.Void
