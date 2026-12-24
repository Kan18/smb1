import Smb.Level.Surface.ArcTick
import Smb.Level.Surface.SkyCarry
import Smb.Level.Surface.CommonStart

/-! # `Arc` at the exit pipe -/
namespace Smb.Level.Surface.Arcs
set_option maxRecDepth 12000
open Smb Smb.Plan Smb.Hardware Smb.Sim Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room

/-- **At the exit pipe** `Arc` holds, at any time. -/
theorem arc_risen {n : Nat} {c : Plan.Core} (h : Risen c) : Arc n c.p.ram :=
  Arc.starts (Wide.risen_high h) (by rw [h.is (a := 0x70A) (v := 0x28) (by simp)]; decide) (by have := h.place; omega)

#print axioms arc_risen
end Smb.Level.Surface.Arcs
