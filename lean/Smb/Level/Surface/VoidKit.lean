import Smb.Level.Surface.VoidArea
import Smb.Level.Surface.OpenKit

/-! # The cuts of a frame in `void`: those of `last` before the end of the slide, with the loader's column followed -/
namespace Smb.Level.Surface.Void
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed

theorem limits : void.limitsOk = true := by native_decide
theorem scrolls : void.free Scroll.moved = true := by native_decide
theorem puts : void.puts sinkCells = true := by native_decide
theorem fits : ([tail1, tail2].all fun cs => void.loadFitsAt cs) = true := by native_decide
theorem void_spec : void.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem low : (gAt void.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide

theorem need (r : Ram) (h : Bed.Tail r) : ∃ cs, void.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true := by
  have f := List.all_eq_true.1 fits
  rcases h with h | ⟨h1, h2⟩
  · refine ⟨tail1, f _ List.mem_cons_self, fun d hd => ?_⟩
    rw [List.mem_singleton.1 hd]; exact Map.low_mem h
  · refine ⟨tail2, f _ (List.mem_cons_of_mem _ List.mem_cons_self), fun d hd => ?_⟩
    simp only [tail2, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h1]
    · exact Map.low_mem h2

/-- What is followed over the frame. -/
def cells : List UInt16 := [0x0E, 0x746, 0x725, 0x726]
def column : List UInt16 := [0x725, 0x726]
/-- `$0E` does not get 3, but at the cut of the pipe. -/
def way : Follow := { held := column, loose := [(0x0E, .set [4, 5, 6, 8, 9, 0xA, 0xB, 0xC])] }
def head : List (Station void) :=
  [(.must, pauseJoint void limits, way), (.gate, markJointAt void limits 0x8175, way), (.opt, scrollJoint void limits scrolls, way), (.opt, sinkJoint void limits puts, way),
    (.opt, markJointAt void limits 0xDE73, way)]
/-- What the loader does otherwise is in the area's memory condition. -/
def loadCutV : Play.Kind × Cut × Follow := (.must, loadCut void.G void.ext[0]!, { held := column, loose := [(0x0E, .set [4, 5, 6, 8, 9, 0xA, 0xB, 0xC])] })
def startOk : Bool := void.startOk cells
def gateOk : Bool := void.gateOk headHints cells
def headOk (h : String) : Bool := void.tripOk h (some (0xAEF6, lastRoam)) none way (cuts2 head) [gateBox stRoam] [] 
def tailOk (h : String) : Bool := void.tripOk h none none way [loadCutV] lastRoam []

/-- The columns with a block are kept apart from the others, wherever a tile is looked up, and up to the store. -/
def columnHints : String := "\n" ++ String.join (["e40b e431", "dcc4 dcf6", "df8f dfb8", "bced bd4b"].map fun s => "splitcb 6 " ++ s ++ " 1 6 7 d e d0\n")
/-- A slot is known by its row in the three routines that use it: the blocks at work, the tiles put back, his head at a block. -/
def slotHints : String := String.join (["be70", "bed4", "bced"].map fun f => "forkrel " ++ f ++ " 8\nforkrel " ++ f ++ " 9\n")

end Smb.Level.Surface.Void
