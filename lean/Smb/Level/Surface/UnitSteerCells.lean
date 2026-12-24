import Smb.Level.Surface.UnitSteer
import Smb.Level.Surface.PoleSoonHold
import Smb.Level.Surface.PoleMove

/-!
# What the pole's theorems read is among the cells that are kept

If `cells` are as they were (`Same`), so are his step's data (`footOf`), the map (`Site`, `Straight`) and his place on the screen (`Inside`, `edge`).
-/
namespace Smb.Level.Surface.Steer
open Smb.Sim Smb.Level Smb.Level.Play Smb.Level.Fall Smb.Level.Surface Smb.Level.Stride
open Smb.Bound.SpeedLink (hc)
open Smb.Bound.Opening33 (readX)

def Same (r r' : Ram) : Prop := ∀ a ∈ cells, r' a = r a

theorem Steers.kept {r : Ram} {c : Smb.Plan.Core} (h : Steers r c) : Same r c.p.ram := h.same
theorem of_all {r r' : Ram} (h : ∀ a ∈ all, r' a = r a) : Same r r' := fun a ha => h a (all_cell ha)

private theorem map_in : ∀ a : UInt16, (footing a || shaft a) = true → a ∈ cells := by
  have : ∀ n < 65536, (footing n.toUInt16 || shaft n.toUInt16) = true → cells.contains n.toUInt16 = true := by native_decide
  intro a h
  have k := this a.toNat a.toNat_lt
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at k
  simpa using k h

variable {r r' : Ram}

theorem Same.airOf (h : Same r r') : airOf r' = airOf r := by
  unfold Smb.Level.Play.airOf
  rw [h 0xCE (by decide), h 0x416 (by decide), h 0x9F (by decide), h 0x433 (by decide), h 0x709 (by decide), h 0x70A (by decide)]
theorem Same.readX (h : Same r r') : readX r' = readX r := by
  unfold Smb.Bound.Opening33.readX
  rw [h 0x57 (by decide), h 0x705 (by decide), h 0x33 (by decide), h 0x45 (by decide), h 0x700 (by decide), h 0x703 (by decide)]
theorem Same.foot (h : Same r r') : footOf r' = footOf r := by
  unfold footOf placeR
  rw [h.airOf, h.readX, h 0x1D (by decide), h 0x6D (by decide), h 0x86 (by decide), h 0x400 (by decide)]
theorem Same.site (h : Same r r') (s : Site r) : Site r' where
  low a ha := (h a (map_in a (by rw [ha]; rfl))).trans (s.low a ha)
  high a ha := by rw [h a (map_in a (by rw [ha, Bool.or_true]))]; exact s.high a ha
  page := by rw [h _ (by decide)]; exact s.page
  x1 := by rw [h _ (by decide)]; exact s.x1
  x3 := by rw [h _ (by decide)]; exact s.x3
  spring := by rw [h _ (by decide)]; exact s.spring
  size := by rw [h _ (by decide)]; exact s.size
  crouch := by rw [h _ (by decide), h _ (by decide)]; exact s.crouch
  dry := by rw [h _ (by decide)]; exact s.dry
  screen := by rw [h _ (by decide)]; exact s.screen
  live := by rw [h _ (by decide)]; exact s.live
  engine := by rw [h _ (by decide)]; exact s.engine
theorem Same.straight (h : Same r r') (s : Straight r) : Straight r' := fun a ha n => by
  rw [h a (map_in a (by rw [ha, Bool.or_true]))]; exact s a ha n

/-- The cells of `hc` but the timer `$785` and the frame counter `$09`. -/
theorem Same.hc (h : Same r r') : hc r' = { hc r with t785 := r' 0x785, fc := r' 0x09 } := by
  unfold Smb.Bound.SpeedLink.hc
  rw [h 0x6D (by decide), h 0x86 (by decide), h 0x400 (by decide), h 0x71A (by decide), h 0x71C (by decide), h 0x71B (by decide), h 0x71D (by decide),
    h 0x3A1 (by decide), h 0x57 (by decide), h 0x6FF (by decide), h 0x755 (by decide)]
theorem Same.inside (h : Same r r') (i : Inside r) : Inside r' := by unfold Inside at *; rw [h.hc]; exact i
theorem Same.edge (h : Same r r') : Stride.edge (Smb.Bound.SpeedLink.hc r') = Stride.edge (Smb.Bound.SpeedLink.hc r) := by rw [h.hc]; rfl
theorem Same.left (h : Same r r') : (Smb.Bound.SpeedLink.hc r').L = (Smb.Bound.SpeedLink.hc r).L := by rw [h.hc]; rfl
theorem Same.dry (h : Same r r') (d : Dry r) : Dry r' := ⟨by rw [h _ (by decide)]; exact d.swim, by rw [h _ (by decide)]; exact d.spring⟩

#print axioms Same.site
#print axioms Same.foot
#print axioms Same.inside
end Smb.Level.Surface.Steer
