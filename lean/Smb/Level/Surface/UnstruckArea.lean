import Smb.Level.Surface.OpenKit
import Smb.Level.Surface.OpenHolds

/-!
# Areas for a frame right of the last block he can strike: data

The sheets of `Opened`, and besides `$0500` and `$0570` are empty (`gone`), which is unit's `Voided`. Then no tile that can be struck is left in a column that his head reaches from pixel 2744 on: the blocks of the columns
168 to 171 and the cells of the columns 200 to 203 are the only ones that may hold one. `spots` are the places he can be at behind his movement, in bands that keep those columns out.
-/
namespace Smb.Level.Surface.Unstruck
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride Open

/-! ## The level's numbers -/

/-- Rows 0 and 7 of column 192. -/
def gone : List Nat := [0x500, 0x570]
/-- Behind his movement, with the sheet of the way: pixel 2744 to 3135. `Open.places` is for the sheet at the pole: 2879 to 3174. -/
def wayPlaces : List (UInt8 × UInt8 × UInt8) := [(0xA, 0xB8, 0xFF), (0xB, 0, 0xDF), (0xB, 0xE0, 0xFF), (0xC, 0, 0x3F)]

/-! ## The areas -/

def without (S : Sheet) : Sheet := { S with bounds := S.bounds.map fun d => if d.1 ∈ gone then (d.1, [0]) else d }
def soonSheet : Sheet := without Open.soonSheet
def lastSheet : Sheet := without Open.lastSheet
def soonBase : Area := .ofText (noEnd (soonSheet.text lastText))
def lastBase : Area := .ofText (noEnd (lastSheet.text lastText))
def soon : Area := entriesFor soonBase [Map.part1, Map.part2]
def last_ : Area := entriesFor lastBase [tail1, tail2]

theorem without_holds {S : Sheet} {r : Ram} (h : S.Holds r) (z : ∀ a ∈ gone, r a.toUInt16 = 0) : (without S).Holds r := by
  obtain ⟨e, i, hi, k⟩ := h
  refine ⟨fun d hd => ?_, i, hi, k⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (show b ∈ S.bounds.map _ from hb)
  by_cases g : u.1 ∈ gone
  · simp only [ite_eq_left g, VS.mem, List.map_cons, List.map_nil]
    rw [z _ g]; decide
  · simp only [ite_eq_right g]
    exact e _ (List.mem_map.2 ⟨u, hu, rfl⟩)

/-! ## The follows and the stations -/


/-- What the turn of the blocks needs from the head: the two slots, the loader's task and the first buffer. -/
def kept : List UInt16 := [0x26, 0x27, 0xA8, 0xA9, 0xBE, 0xBF, 0xD7, 0xD8, 0x43C, 0x43D, 0x3EC, 0x3ED, 0x300, 0x301]
def front : Follow := { held := poised.held ++ kept }
def back : Follow := { held := loading.held ++ kept }
def cells : List UInt16 := poisedCells ++ kept

structure Kit (A : Area) where
  lim : A.limitsOk = true
  tock : A.puts tockCells = true
  move : A.stretchAt frameHints [8, 0xA] [] = true
  spots : List Cells

variable {A : Area}
def Kit.js (K : Kit A) : List (Station A) :=
  [(.must, pauseJoint A K.lim, front), (.gate, incJoint A K.lim K.tock, front), (.each, altJoint (moveJointAt A K.lim [8, 0xA] K.move) K.spots, back)]
def Kit.headOk (K : Kit A) (h : String) : Bool := A.tripOk h (some (0xAEF6, Easy.middle)) none front (cuts2 K.js) [gateBox st8] []
def bandsBy (l : List (UInt8 × UInt8 × UInt8)) : List Cells := (bandsOf l).flatMap fun p => Bed.heights.map (· ++ p)

def soonKit : Kit soon := ⟨by native_decide, by native_decide, by native_decide, bandsBy wayPlaces⟩
def lastKit : Kit last_ := ⟨by native_decide, by native_decide, by native_decide, bandsBy Open.places⟩

end Smb.Level.Surface.Unstruck
