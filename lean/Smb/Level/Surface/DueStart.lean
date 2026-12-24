import Smb.Level.Play.DueJoint
import Smb.Level.Surface.Approach

/-! # The loader is in time when he comes out of the exit pipe -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Sim Smb.Abs Smb.Sum Smb.Level.Play Smb.Level.Room

open Smb.Bound.Sweep in
theorem risen_load : exactly Rise.arrival [(0x71A, 10), (0x71C, 0), (0x71F, 0), (0x725, 11), (0x726, 8), (0x72C, 0x5E), (0x73D, 0)] = true := by native_decide

/-- The screen is at pixel 2560, column 184 is next, and nothing was scrolled. -/
theorem _root_.Smb.Level.Room.Risen.keel {c : Plan.Core} (h : Risen c) : Keel 0 c.p.ram := by
  have r := h.fits.exactly risen_load
  have a := r.atByte 0x71A 10 (by decide)
  have b := r.atByte 0x71C 0 (by decide)
  have t := r.atByte 0x71F 0 (by decide)
  have p := r.atByte 0x725 11 (by decide)
  have q := r.atByte 0x726 8 (by decide)
  have s := r.atByte 0x73D 0 (by decide)
  have o := r.atByte 0x72C 0x5E (by decide)
  refine ⟨?_, by rw [t]; decide, by rw [t, s]; decide, fun e => by rw [o] at e; cases e⟩
  unfold ahead rest Smb.Sum.column Scroll.screen; rw [a, b, t, p, q, s]; decide

#print axioms Risen.keel
end Smb.Level.Surface
