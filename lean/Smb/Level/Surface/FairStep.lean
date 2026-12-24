import Smb.Level.Surface.FairMove
import Smb.Level.Play.Body
import Smb.Level.Play.Sized
import Smb.Level.Surface.PoleFalls

/-!
# `Fair` through the things that happen to him, on the ROM's cells

`Airy r`: his vertical speed is in the game's range, his height and speed are `Fair`, and if he stands he stands on a row. It is kept by his routine (`Airy.went`), by a store
to `$9F` on the way up (`Airy.hits`: a ceiling, a block, a broken brick), by a landing (`Airy.lands`) and by a stomp with `$9F` from 1 to `$7F` (`Airy.stomps`).
-/
namespace Smb.Level.Surface.Falling
open Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Stride Smb.Level.Surface
open Smb.Bound.Opening33 (source raw)

structure Airy (r : Ram) : Prop where
  speed : Fall.vOk (r 0x9F) (r 0x433) (r 0x70A) = true
  fair : Fair (airOf r)
  row : r 0x1D = 0 → (airOf r).p &&& 0xF00 = 0 ∧ (airOf r).w = 0

variable {r r' : Ram}

/-- His cells are kept; he may have begun to fall. -/
theorem Airy.keeps (h : Airy r) (e : ∀ i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A] : List UInt16), r' i = r i)
    (s : r' 0x1D = r 0x1D ∨ r' 0x1D ≠ 0) : Airy r' := by
  have a := airOf_congr e
  refine ⟨by rw [e _ (by decide), e _ (by decide), e _ (by decide)]; exact h.speed, a ▸ h.fair, fun z => ?_⟩
  rw [a]
  rcases s with s | s
  · exact h.row (s ▸ z)
  · exact absurd z s

/-- **His routine.** -/
theorem Airy.went (h : Airy r) (st : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) (d : Dry r) (n : r 0x0E ≠ 0x0B) (g : AgreeM r' (moveRam r)) : Airy r' := by
  have e (i : UInt16) (hi : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D] : List UInt16)) : r' i = moveRam r i := g i (by revert i; decide)
  have a : airOf r' = airOf (moveRam r) := airOf_congr fun i hi => e i (by revert i; decide)
  have f : Fall.Falls (moveRam r) := by rw [moveRam_eq]; exact move_falls' d ⟨h.speed, st⟩ n
  refine ⟨(f.congr fun i hi => e i (by revert i; decide)).speed, ?_, fun z => ?_⟩
  · rw [a]
    rcases air_goes d n st with ⟨_, _, k⟩ | ⟨s, _, k⟩ | ⟨_, _, k⟩
    · rw [k]; exact h.fair
    · rw [k]; exact leap_fair (h.row s).1 _
    · exact h.fair.ways k
  · rw [e _ (by decide)] at z
    rw [a]
    rcases air_goes d n st with ⟨s, _, k⟩ | ⟨_, s, _⟩ | ⟨s, s', _⟩
    · rw [k]; exact h.row s
    · rw [z] at s; cases s
    · exact absurd (s'.symm.trans z) s

theorem up_w (h : 0x80 ≤ r 0x9F) : 0x8000 ≤ (airOf r).w := by
  simp only [airOf, cat]
  generalize r 0x9F = a at *; generalize r 0x433 = b at *
  bv_decide

theorem up_ne (h : 0x80 ≤ r 0x9F) : (airOf r).w ≠ 0 := by
  simp only [airOf, cat]
  generalize r 0x9F = a at *; generalize r 0x433 = b at *
  bv_decide

theorem cat_low (v w a b : UInt8) : cat v b = cat v 0 ||| (cat a b &&& 0xFF) := by simp only [cat]; bv_decide

/-- **A store to `$9F` on the way up**: 1 at a ceiling, 0 at a block, `$FE` at a brick that breaks. -/
theorem Airy.hits (h : Airy r) (up : 0x80 ≤ r 0x9F) (v : r' 0x9F = 1 ∨ r' 0x9F = 0 ∨ r' 0x9F = 0xFE)
    (e : ∀ i ∈ ([0xCE, 0x416, 0x433, 0x709, 0x70A, 0x1D] : List UInt16), r' i = r i) : Airy r' := by
  have a : airOf r' = { airOf r with w := cat (r' 0x9F) (r 0x433) } := by
    unfold airOf; rw [e 0xCE (by decide), e 0x416 (by decide), e 0x433 (by decide), e 0x709 (by decide), e 0x70A (by decide)]
  refine ⟨?_, ?_, fun z => ?_⟩
  · rw [e 0x433 (by decide), e 0x70A (by decide)]
    have sp := h.speed
    generalize r 0x9F = a at *; generalize r 0x433 = b at *; generalize r 0x70A = d at *; generalize r' 0x9F = w at *
    simp only [vOk] at *; bv_decide
  · rw [a]
    rcases v with v | v | v <;> rw [v, cat_low _ 0 (r 0x9F)]
    · exact h.fair.bump (up_w up)
    · have := h.fair.block (up_w up)
      unfold blocked at this
      rw [show cat 0 0 = 0 from rfl, UInt16.zero_or]; exact this
    · exact h.fair.brick (up_w up)
  · exact absurd (h.row ((e 0x1D (by decide)).symm.trans z)).2 (up_ne up)

/-- **While his size changes.** -/
theorem Airy.sizes (h : Airy r) (st : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) (d : Dry r) (g : AgreeM r' (sizeRam r)) : Airy r' := by
  have e (i : UInt16) (hi : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D] : List UInt16)) : r' i = sizeRam r i := g i (by revert i; decide)
  have a : airOf r' = airOf (sizeRam r) := airOf_congr fun i hi => e i (by revert i; decide)
  have sp : vOk (r' 0x9F) (r' 0x433) (r' 0x70A) = true := by
    have f : Fall.Falls (sizeRam r) := size_falls d ⟨h.speed, st⟩
    rw [e _ (by decide), e _ (by decide), e _ (by decide)]; exact f.speed
  refine ⟨sp, ?_, fun z => ?_⟩
  · rw [a]
    rcases air_sizes d st with ⟨_, k⟩ | ⟨s, _, k⟩
    · rw [k]; exact h.fair
    · rw [k]; exact leap_waits (h.row s).1 _
  · rw [e _ (by decide)] at z
    rw [a]
    rcases air_sizes d st with ⟨s, k⟩ | ⟨_, s, _⟩
    · rw [k]; exact h.row (s.symm.trans z)
    · rw [z] at s; cases s

/-- **A landing.** -/
theorem Airy.lands (h : Airy r) (c : r' 0xCE = r 0xCE &&& 0xF0) (v : r' 0x9F = 0) (w : r' 0x433 = 0)
    (e : ∀ i ∈ ([0x416, 0x709, 0x70A] : List UInt16), r' i = r i) : Airy r' := by
  have a : airOf r' = landed (airOf r) := by
    unfold airOf landed
    rw [c, v, w, e 0x416 (by decide), e 0x709 (by decide), e 0x70A (by decide)]
    simp only [AirS.mk.injEq, and_true]
    refine ⟨?_, rfl⟩
    simp only [cat]
    generalize r 0xCE = a; generalize r 0x416 = b
    bv_decide
  refine ⟨?_, a ▸ h.fair.lands, fun _ => by rw [a]; exact ⟨row_land _, rfl⟩⟩
  rw [v, w, e 0x70A (by decide)]
  have sp := h.speed
  generalize r 0x9F = a at *; generalize r 0x433 = b at *; generalize r 0x70A = d at *
  simp only [vOk] at *; bv_decide

/-- **A stomp**, with `$9F` from 1 to `$7F`, or in the frame of another one, where nothing changes. -/
theorem Airy.stomps (h : Airy r) (dn : 1 ≤ r 0x9F ∧ r 0x9F < 0x80 ∨ r 0x9F = 0xFC) (v : r' 0x9F = 0xFC)
    (e : ∀ i ∈ ([0xCE, 0x416, 0x433, 0x709, 0x70A, 0x1D] : List UInt16), r' i = r i) : Airy r' := by
  rcases dn with dn | dn
  · have a : airOf r' = { airOf r with w := cat (r' 0x9F) (r 0x433) } := by
      unfold airOf; rw [e 0xCE (by decide), e 0x416 (by decide), e 0x433 (by decide), e 0x709 (by decide), e 0x70A (by decide)]
    refine ⟨?_, ?_, fun z => ?_⟩
    · rw [e 0x433 (by decide), e 0x70A (by decide), v]
      have sp := h.speed
      generalize r 0x9F = a at *; generalize r 0x433 = b at *; generalize r 0x70A = d at *
      simp only [vOk] at *; bv_decide
    · rw [a, v, cat_low _ 0 (r 0x9F)]
      refine h.fair.stomps ?_ ?_ <;>
      · simp only [airOf, cat]
        generalize r 0x9F = a at *; generalize r 0x433 = b at *
        bv_decide
    · refine absurd (h.row ((e 0x1D (by decide)).symm.trans z)).2 ?_
      simp only [airOf, cat]
      generalize r 0x9F = a at *; generalize r 0x433 = b at *
      bv_decide
  · refine h.keeps (fun i hi => ?_) (.inl (e _ (by decide)))
    by_cases i9 : i = 0x9F
    · rw [i9, v, dn]
    · exact e i (by revert i; decide)

#print axioms Airy.went
#print axioms Airy.sizes
#print axioms Airy.hits
#print axioms Airy.lands
#print axioms Airy.stomps
end Smb.Level.Surface.Falling
