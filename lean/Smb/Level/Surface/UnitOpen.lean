import Smb.Level.Surface.UnitPlaced
import Smb.Level.Play.EndingTicks

/-!
# 1943 frames, from named conditions

`bound_1943_of_ways` with the two parts that are proved put in: the beat of the ending (`beats`) and small Mario's way to pixel 3155 (`herded_way`). Open are

* an invariant `X` for the map from the exit pipe on (`Carried X`),
* the 9 frames to the pole with that frame's digits (`ToGrab`),
* the 125 moves of the slide and the walk (`ToDoor`),
* everyone else and the other ways (`aside`, `legs`).
-/
namespace Smb.Level.Surface.Unit
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface

/-- Once he has arrived a frame moves `$77F`, or it leaves the ending's cells alone. -/
theorem beats (M : Nat) : Beats M := beats_of_ticks fun he hb h4 h7 small slots => arrived_ticks he hb h4 h7 small slots

theorem bound_1943_of_open {b : Nat} {ι : Type} (A : ι → Cls) {X Onto : Cls} (C : Carried X)
    (G : ToGrab b (Placed fun q c => Herd400 q c ∧ X q c) Onto) (D : ToDoor b Onto)
    (aside : ∀ q c, Aside b q c → ∃ i, A i q c) (legs : ∀ i, Leg oneOne 1910 (A i) fun q c => ∃ j, A j q c) : Plan.CpuCleanBound 1943 :=
  bound_1943_of_ways A (herded_way C) G D (beats 1731) aside legs

#print axioms beats
#print axioms bound_1943_of_open
end Smb.Level.Surface.Unit
