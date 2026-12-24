import Smb.Level.Surface.LaidPole
import Smb.Level.Surface.CommonNear
import Smb.Level.Surface.VoidMap

/-!
# The facts of the map that the common class asks for by the pole

`charted`: `Common.Charted` from `Laid`, for whoever is on the screen in front of the pole **in normal control**. `Charts` in `CommonNear` leaves out that `$0E` is 8, but `Steer.Ground` has it as a field, so for a
Mario who is hurt or frozen `Charted.ground` does not hold from pixel 3133.5 on. `ChartsPlay` is `Charts` with that premise, and `charts` proves it; before pixel 3133.5 nothing is asked of `$0E` (`charted_before`).

The rows over the stairs, and between them and the pole's block, need `Void.Bare` beside `Laid`: rows 0 and 7 of column 192. Asked for by name: `PoleTold`, the sheet has the whole pole (`pole_told` in `OpenClose`).
-/
namespace Smb.Level.Surface.Common
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Level.Surface.Arcs (Hills)
open Smb.Level.Surface.Steer (Cleared)

/-! ## The level's numbers, places in 1/256 pixel -/

namespace AtMast
/-- Pixel 3162. -/
abbrev mast : Nat := 809472
/-- Pixel 3133.5: from here on `Charted` speaks of the columns 196 to 200. -/
abbrev reach : Nat := 802176
theorem numbers : mast = 809472 ∧ reach = 802176 ∧ PoleEnd.lane = 3162 := ⟨rfl, rfl, rfl⟩
end AtMast
open AtMast

variable {c : Plan.Core}

/-- `Charts`, for whoever is in normal control. -/
def ChartsPlay : Prop := ∀ {c : Plan.Core}, Laid c → Void.Bare c.p.ram → Wide.Whole 3162 c.p.ram → placeR c.p.ram < mast → c.p.ram 0x0E = 8 → Charted c.p.ram

/-- All the fields but `ground`, whatever he is doing. -/
theorem charted_of (T : PoleTold) (h : Laid c) (B : Void.Bare c.p.ram) (W : Wide.Whole 3162 c.p.ram) (left : placeR c.p.ram < mast)
    (ground : reach ≤ placeR c.p.ram → Steer.Ground c.p.ram) : Charted c.p.ram where
  ground := ground
  whole p := h.unbroken T W (by omega)
  hills := Void.hills_of h.opened B
  cleared := Void.Laid.cleared h B
  lintel := h.opened.lintel
  ways p := h.ways W p (by have := numbers; omega)

/-- **The map's facts by the pole**, in normal control. -/
theorem charts (T : PoleTold) : ChartsPlay := fun h B W left e8 => charted_of T h B W left (h.ground W e8)

/-- Before pixel 3133.5, whatever he is doing. -/
theorem charted_before (T : PoleTold) (h : Laid c) (B : Void.Bare c.p.ram) (W : Wide.Whole 3162 c.p.ram) (left : placeR c.p.ram < reach) : Charted c.p.ram :=
  charted_of T h B W (by have := numbers; omega) fun p => absurd left (by omega)

/-- `Steer.Ground` is a statement about normal control: this is why `Charts` cannot follow from `Laid` and the place alone. -/
theorem Charted.plays {r : Ram} (h : Charted r) (far : reach ≤ placeR r) : r 0x0E = 8 := (h.ground far).engine

#print axioms charts
#print axioms charted_before
end Smb.Level.Surface.Common
