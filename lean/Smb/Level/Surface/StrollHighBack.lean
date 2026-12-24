import Smb.Level.Surface.StrollHighLeg

/-!
# From a high grab with the screen's left edge from `$B67` to `$B6A`

Behind the slide the screen puts him off the pole into the stairs in front of it, above their lowest row, and in that same frame a step stops him: `$746` goes up. So `Unit.Door` ends on the pole, and
nothing is asked of the stairs' tiles or of the loader.

`high_edge_door`: 61 moves of `$77F`, the slide. With the edge at `$B67` there is no more: he comes off in the next frame.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.SpeedLink (HC hc)

variable {lo hi : UInt16} {y : UInt8} {c : Plan.Core}

/-- Behind the slide he is on the way to the castle. -/
theorem SlipEnd.door (h : SlipEnd lo hi y c) : Unit.Door c :=
  ⟨h.at_.entry, h.at_.aligned, h.by_.up, h.engine, one_of h.at_.state.calm (by simp), h.at_.untouched⟩

/-- A high grab with the screen's left edge from `$B67` to `$B6A`. -/
def HighBackEdge (c : Plan.Core) : Prop := ∃ y, HighAny 0xB67 0xB6A y c

/-- **From there to the end of the slide: 61 moves of `$77F`.** -/
theorem high_edge_door (N E m : Nat) : Leg oneOne 1910 (fun q c => HighBackEdge c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + 61) E q c.p.ram := by
  rintro q c ⟨⟨y, h⟩, h2⟩
  exact (slip_leg (by decide) (by decide) y N E m).mono (fun _ _ h => h) (fun _ _ _ x => ⟨x.1.door, x.2⟩) q c ⟨h, h2⟩

#print axioms high_edge_door
end Smb.Level.Surface.Home
