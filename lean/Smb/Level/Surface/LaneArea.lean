import Smb.Level.Surface.OpenKit
import Smb.Level.Surface.OpenHolds
import Smb.Level.Surface.SmartSizes
import Smb.Level.Surface.LaneKit

/-!
# From the start of a frame to the enemies, with the goombas followed: the areas and what is run

`late` lets a block be hit in row 11, for it knows nothing of the block buffer. `soonS` and `lastS` are `late` with the bounds of the sheets of `Opened` for each cell (OpenArea.lean), so row 11
is as `soleC` says at each step, his collision included. The loader's turn comes behind the enemies, so its relation is not wanted here, and `ext` is empty.

`Walks`: his routine in such an area, also while his size changes. `heldH` is all that is said of the slots, the goombas' heights, and the floor of columns 184 to 187.
-/
namespace Smb.Level.Surface.Lanes
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Bed Stride

/-- An area's text with the bounds `l` for single cells. -/
def boundText (l : List (Nat × List Nat)) (s : String) : String :=
  "\n".intercalate ((s.splitOn "\n").map fun line => match line.splitOn " " with
    | "global" :: a :: _ => match l.find? fun d => Bed.hex d.1 == a with
      | some d => " ".intercalate ("global" :: a :: d.2.map Bed.hex)
      | none => line
    | _ => line) ++ "\n"
def soonS : Area := { Area.ofText (boundText Open.soonSheet.bounds foesText) with ext := #[] }
def lastS : Area := { Area.ofText (boundText Open.lastSheet.bounds foesText) with ext := #[] }

/-- `B` is `D` with the cells `l`. -/
def addsOk (D B : Area) (l : Cells) : Bool :=
  decide (B.G.size ≤ 0x800) && (D.world == B.world && D.level == B.level) && decide (B.rels = D.rels) &&
    (List.range 0x800).all fun i => meets (gAt D.G i.toUInt16) (says l i.toUInt16) (gAt B.G i.toUInt16)

theorem adds_mem {D B : Area} {l : Cells} (h : addsOk D B l = true) {r : Ram} (m : D.Mem r) (k : Has l r) : B.Mem r := by
  simp only [addsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h2, h3, h4⟩, h5⟩, h8⟩ := h
  refine ⟨by have := m.base; unfold Area.Base at this ⊢; rwa [← h3, ← h4], fun a => ?_, fun n hn => ?_⟩
  · by_cases l : a.toNat < 0x800
    · have := h8 a.toNat l
      rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at this
      exact meets_mem this (m.glob a) (says_mem k a)
    · rw [Due.beyond h2 (Nat.le_of_not_lt l)]; rfl
  · rw [h5] at hn ⊢; exact m.rel n hn

theorem soon_adds : addsOk late soonS Open.soonSheet.extra = true := by native_decide
theorem last_adds : addsOk late lastS Open.lastSheet.extra = true := by native_decide
theorem sole_adds : addsOk late soleA soleC = true := by native_decide
theorem soon_late : soonS.widensTo late = true := by native_decide
theorem last_late : lastS.widensTo late = true := by native_decide
theorem sole_late : soleA.widensTo late = true := by native_decide
theorem soon_same : soonS.spec = late.spec := Area.spec_eq (by native_decide) (by native_decide) (by native_decide)
theorem last_same : lastS.spec = late.spec := Area.spec_eq (by native_decide) (by native_decide) (by native_decide)
theorem sole_same : soleA.spec = late.spec := Area.spec_eq (by native_decide) (by native_decide) (by native_decide)
theorem soon_soles : (soleC.all fun d => (gAt soonS.G d.1).sub d.2) = true := by native_decide
theorem last_soles : (soleC.all fun d => (gAt lastS.G d.1).sub d.2) = true := by native_decide
theorem sole_soles : (soleC.all fun d => (gAt soleA.G d.1).sub d.2) = true := by native_decide

/-! ## The stations -/

def heldH : List UInt16 := heights ++ allKept.held ++ newFloor
def more (m : Follow) : Follow := { m with held := m.held ++ heldH }
def startCells : List UInt16 := poisedCells ++ heldH

variable (A : Area)
structure Walks : Prop where
  lim : A.limitsOk = true
  tock : A.puts tockCells = true
  move : A.stretchAt frameHints [8, 0xA] [] = true
  size : A.stretchAt frameHints [0xA] [(0x70B, .set [1])] = true
theorem soon_walks : Walks soonS := ⟨by native_decide, by native_decide, by native_decide, by native_decide⟩
theorem last_walks : Walks lastS := ⟨by native_decide, by native_decide, by native_decide, by native_decide⟩

/-- Heights, and in `lastS` places as well: no probe of his reads column 173 there, which shares its cells with the brick's. -/
def placed (l : List Cells) : List Cells := (bandsOf Open.places).flatMap fun p => l.map (· ++ p)

/-! ## Frozen -/

/-- Hurt, before he moves and in the frame in which the injury ends. -/
def stills : List (UInt8 × UInt8 × UInt8) := [(0xA, 0xF1, 0xFF), (0xA, 0xC9, 0xC9)]
theorem late_tock : late.puts tockCells = true := by native_decide

end Smb.Level.Surface.Lanes
