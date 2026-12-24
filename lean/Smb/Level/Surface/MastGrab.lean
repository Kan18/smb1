import Smb.Level.Surface.MastMap
import Smb.Level.Surface.PoleFooting

/-!
# A low grab, and the floor under him, at a pole in any column

`grabs_slide`: the branch that puts him on the pole is the same in the moved state. `low_grab_at`: held at `$A5` or lower down, he was rising, at one of the four pixels `16 P` − 10, − 9, + 8, + 9.
`under_at`: the floor under his left foot (`Site.under`).
-/
namespace Smb.Level.Surface.Mast
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Surface Smb.Level.Play
open Smb.Level.Surface.Soon (footCol Under)
set_option maxRecDepth 12000

variable {q r : Ram} {i d : UInt16} {P : Nat} {k : UInt8}

theorem grabs_slide (w : d &&& (0xF : UInt16) = 0) (f : Fair r) (g : Grabs r k) : Grabs (slide d r) k := by
  have s := side_slide w f
  have t := side_tiles w f
  have kc : slide d (sideInput r) 0xCE = sideInput r 0xCE := slide_stays (by decide)
  obtain ⟨g1, g2, ⟨b1, b2, b3, b4⟩, g4⟩ := g
  have h8 : 8 ≤ sideInput r 0xCE := (in_rows _ b1.2).2.2.2.2 b1.1
  refine ⟨enter_slide.2.trans g1, by rw [pre_slide, box_slide, (foot_says w f.posed).2.2.1]; exact g2, ?_, by rw [s]; unfold window at g4 ⊢; rw [slide_digit w]; exact g4⟩
  rw [s]
  refine ⟨by rw [kc]; exact b1, by rw [(t.1 b1.1).1]; exact b2, ?_, ?_⟩
  · exact b3.imp id fun ⟨e, z, u⟩ => ⟨e, by rw [(t.2 h8).1]; exact z, by rw [(t.1 b1.1).2]; exact u⟩
  · rcases b3 with e | ⟨e, _⟩ <;> rw [e] at b4 ⊢
    · rw [(t.2 h8).1]; exact b4
    · rw [(t.2 h8).2]; exact b4

/-- **`low_grab`** for any pole: the pixels are counted from it. -/
theorem low_grab_at (lt : 16 * P < 65536) (a : 16 * P ≤ Push.px r + 32) (b : Push.px r < 16 * P + 32) (n : Ready (moved P r)) (g : Grabs r k) (low : 0xA5 ≤ sideInput r 0xCE) :
    sideInput r 0xCE = r 0xCE ∧ r 0xCE ≤ 0xA7 ∧ 0x80 ≤ r 0x9F ∧ (Push.px r + 10 = 16 * P ∨ Push.px r + 9 = 16 * P ∨ Push.px r = 16 * P + 8 ∨ Push.px r = 16 * P + 9) := by
  have f : Fair r := (fair_of (.inl n)).slide
  have s := moved_side (.inl n) (i := 0xCE) (by decide)
  have x := (page_moved lt a b).2
  obtain ⟨c1, c2, c3, c4⟩ := low_grab (grabs_slide (shift_whole P) f g) n.map n.page n.x1 n.x2 n.spring n.size n.crouch (by rw [s]; exact low)
  have e : slide (shift P) r 0xCE = r 0xCE := slide_stays (by decide)
  have e9 : slide (shift P) r 0x9F = r 0x9F := slide_stays (by decide)
  rw [s, e] at c1
  rw [e] at c2
  rw [e9] at c3
  refine ⟨c1, c2, c3, ?_⟩
  have v {u : UInt8} (h : slide (shift P) r 0x86 = u) : u.toNat = Push.px r + 96 - 16 * P := by rw [← h]; exact x
  rcases c4 with h | h | h | h
  · have := v h; exact .inl (by have : 86 = Push.px r + 96 - 16 * P := this; omega)
  · have := v h; exact .inr (.inl (by have : 87 = Push.px r + 96 - 16 * P := this; omega))
  · have := v h; exact .inr (.inr (.inl (by have : 104 = Push.px r + 96 - 16 * P := this; omega)))
  · have := v h; exact .inr (.inr (.inr (by have : 105 = Push.px r + 96 - 16 * P := this; omega)))

/-! ## The floor under him -/

theorem floor_cell (c : UInt16) : inside (Soon.floorCell c) = true ∧ colOf (Soon.floorCell c) = c &&& (0x1F : UInt16) ∧ rowIn (Soon.floorCell c) = 0xB0 ∧ Soon.floorCell c = cellIn (c &&& (0x1F : UInt16)) 0xB0 := by
  unfold inside colOf rowIn Soon.floorCell cellIn; refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide
theorem col_word : footCol r = (word (r 0x6D) (r 0x86) + 3) >>> (4 : UInt16) := by
  unfold footCol word; generalize r 0x6D = a, r 0x86 = b; bv_decide
theorem floor_slide (w : d &&& (0xF : UInt16) = 0) : inside (Soon.floorCell (footCol (slide d r))) = true ∧ back d (Soon.floorCell (footCol (slide d r))) = Soon.floorCell (footCol r) := by
  obtain ⟨a, b, c, _⟩ := floor_cell (footCol (slide d r))
  refine ⟨a, ?_⟩
  unfold back
  rw [b, c, (floor_cell (footCol r)).2.2.2, col_word, col_word, slide_page, slide_x, word_split]
  congr 1
  generalize word (r 0x6D) (r 0x86) = v; bv_decide
/-- **`Site.under`.** -/
theorem under_at (s : SiteAt P r) : Under r := fun y => by
  have k := Soon.Site.under s (by rw [moved_stays (i := 0xCE) (by decide)]; exact y)
  obtain ⟨a, b⟩ := floor_slide (r := r) (shift_whole P)
  unfold moved at k
  rwa [slide_in a, b] at k

#print axioms low_grab_at
#print axioms under_at
end Smb.Level.Surface.Mast
