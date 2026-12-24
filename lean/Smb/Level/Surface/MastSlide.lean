import Smb.Level.Surface.PoleAbove

/-!
# The collision with the level, moved by whole columns

`slide d r`: the state `r` with everything `d` pixels further right (`d` a multiple of 16, modulo 65536): his place, both edges of the screen, and the columns of the block buffer, which has 32 of them.
The collision reads the level only through `bbTile`, and `bbTile` does not see the move (`tile_slide`), whatever the page. So all its closed forms commute with `slide`: `pre_slide`, `foot_slide`, `side_slide`.
What is proved at 1-1's pole for a state then holds for the same state at any other column. Nothing here is about one level.
-/
namespace Smb.Level.Surface.Mast
open Smb Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Surface
set_option maxRecDepth 12000

/-! ## The move -/

def word (h l : UInt8) : UInt16 := h.toUInt16 <<< 8 ||| l.toUInt16
def hi (w : UInt16) : UInt8 := (w >>> 8).toUInt8
def lo (w : UInt16) : UInt8 := w.toUInt8
/-- In the block buffer: 13 rows of 16 cells for the columns 0 to 15, and again for 16 to 31. -/
def inside (a : UInt16) : Bool := 0x500 ≤ a && a < 0x6A0
/-- The cell of column `c` (0 to 31) in the row that begins `v` cells behind the first one. -/
def cellIn (c v : UInt16) : UInt16 := (0x500 : UInt16) + (c &&& (0xF : UInt16)) + (bif c < 16 then (0 : UInt16) else 0xD0) + v
/-- And back: the column, the row. -/
def colOf (a : UInt16) : UInt16 := (a &&& (0xF : UInt16)) + (bif a < 0x5D0 then (0 : UInt16) else 16)
def rowIn (a : UInt16) : UInt16 := (a - (bif a < 0x5D0 then (0x500 : UInt16) else 0x5D0)) &&& (0xF0 : UInt16)
/-- The cell of the same row, `d` pixels further left. -/
def back (d a : UInt16) : UInt16 := cellIn ((colOf a - (d >>> (4 : UInt16))) &&& (0x1F : UInt16)) (rowIn a)
def slide (d : UInt16) (r : Ram) : Ram := fun i =>
  bif i == 0x6D then hi (word (r 0x6D) (r 0x86) + d)
  else bif i == 0x86 then lo (word (r 0x6D) (r 0x86) + d)
  else bif i == 0x71A then hi (word (r 0x71A) (r 0x71C) + d)
  else bif i == 0x71C then lo (word (r 0x71A) (r 0x71C) + d)
  else bif i == 0x71B then hi (word (r 0x71B) (r 0x71D) + d)
  else bif i == 0x71D then lo (word (r 0x71B) (r 0x71D) + d)
  else bif inside i then r (back d i) else r i

/-- The cells that are not moved. -/
def stays (i : UInt16) : Bool := !(i == 0x6D || i == 0x86 || i == 0x71A || i == 0x71C || i == 0x71B || i == 0x71D || inside i)

variable {d : UInt16} {q r : Ram} {i : UInt16}
theorem slide_stays (h : stays i = true) : slide d r i = r i := by
  unfold stays at h
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, e⟩, f⟩, g⟩, k⟩ := h
  simp only [slide, a, b, c, e, f, g, k, Bool.cond_false]
theorem slide_in (h : inside i = true) : slide d r i = r (back d i) := by
  have n : (i == 0x6D) = false ∧ (i == 0x86) = false ∧ (i == 0x71A) = false ∧ (i == 0x71C) = false ∧ (i == 0x71B) = false ∧ (i == 0x71D) = false := by
    revert h; unfold inside; bv_decide
  obtain ⟨a, b, c, e, f, g⟩ := n
  simp only [slide, a, b, c, e, f, g, h, Bool.cond_false, Bool.cond_true]
theorem cell_facts (c v : UInt16) (hc : c < 32) (hv : v ≤ 0xC0) (r : v &&& (0xF : UInt16) = 0) :
    inside (cellIn c v) = true ∧ colOf (cellIn c v) = c ∧ rowIn (cellIn c v) = v ∧ cellIn c v &&& (0x7FF : UInt16) = cellIn c v := by
  unfold inside colOf rowIn cellIn; refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide
theorem slide_page : slide d r 0x6D = hi (word (r 0x6D) (r 0x86) + d) := rfl
theorem slide_x : slide d r 0x86 = lo (word (r 0x6D) (r 0x86) + d) := rfl
theorem slide_left : slide d r 0x71C = lo (word (r 0x71A) (r 0x71C) + d) := rfl
theorem back_in (h : inside i = true) : inside (back d i) = true := by
  have a : rowIn i ≤ 0xC0 ∧ rowIn i &&& (0xF : UInt16) = 0 := by revert h; unfold inside rowIn; intro h; constructor <;> bv_decide
  exact (cell_facts _ _ (by generalize colOf i - (d >>> (4 : UInt16)) = c; bv_decide) a.1 a.2).1

/-- The low digit of his pixel, and how far he is from the screen's edge, do not change. -/
theorem slide_digit (w : d &&& (0xF : UInt16) = 0) : slide d r 0x86 &&& 15 = r 0x86 &&& 15 := by
  rw [slide_x]; unfold lo word; generalize r 0x6D = a, r 0x86 = b; bv_decide
theorem slide_gap : slide d r 0x86 - slide d r 0x71C = r 0x86 - r 0x71C := by
  rw [slide_x, slide_left]; unfold lo word; generalize r 0x6D = a, r 0x86 = b, r 0x71A = c, r 0x71C = e; bv_decide

/-! ## The tiles -/

/-- The cell that a probe at (`x + dx`, `y + dy`) on page `g` reads. -/
def spotOf (g x y dx dy : UInt8) : UInt16 :=
  (((0x05 : UInt16) <<< 8 ||| (((((((g : UInt8) + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4) |||
      ((dx + x) >>> 4)) &&& 0x0F) + (bif (((g + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4 |||
      ((dx + x) >>> 4)) >>> 4 == 0 then 0x00 else 0xD0)).toUInt16) + (((y + dy) &&& 0xF0) - 0x20).toUInt16) &&& 0x7FF
theorem tile_spot (k : UInt8) : bbTile cart q 0 k = q (spotOf (q 0x6D) (q 0x86) (q 0xCE) (bbXAdd cart k) (bbYAdd cart k)) := by
  have ex : bbXPos q 0 = q 0x86 := by unfold bbXPos; exact congrArg q (by decide)
  have ey : bbYPos q 0 = q 0xCE := by unfold bbYPos; exact congrArg q (by decide)
  have ep : bbPage q 0 = q 0x6D := by unfold bbPage; exact congrArg q (by decide)
  rw [← ex, ← ey, ← ep]; rfl

theorem row_facts (v : UInt8) (l : 0x20 ≤ v) (h : v < 0xF0) : ((v &&& 0xF0) - 0x20).toUInt16 ≤ 0xC0 ∧ ((v &&& 0xF0) - 0x20).toUInt16 &&& (0xF : UInt16) = 0 := by constructor <;> bv_decide
/-- The column of a probe. -/
def probeCol (g x dx : UInt8) : UInt16 := ((word g x + dx.toUInt16) >>> (4 : UInt16)) &&& (0x1F : UInt16)
theorem col_lt (g x dx : UInt8) : probeCol g x dx < 32 := by unfold probeCol; generalize (word g x + dx.toUInt16) = a; bv_decide
theorem low_form (g x dx : UInt8) : ((0x05 : UInt16) <<< 8 ||| (((((((g : UInt8) + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4) |||
      ((dx + x) >>> 4)) &&& 0x0F) + (bif (((g + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4 |||
      ((dx + x) >>> 4)) >>> 4 == 0 then 0x00 else 0xD0)).toUInt16) = cellIn (probeCol g x dx) 0 := by
  unfold cellIn probeCol word; bv_decide
theorem col_slide (d : UInt16) (g x dx : UInt8) (w : d &&& (0xF : UInt16) = 0) :
    (probeCol (hi (word g x + d)) (lo (word g x + d)) dx - (d >>> (4 : UInt16))) &&& (0x1F : UInt16) = probeCol g x dx := by
  have e : word (hi (word g x + d)) (lo (word g x + d)) = word g x + d := by generalize word g x + d = v; unfold word hi lo; bv_decide
  unfold probeCol; rw [e]
  generalize word g x = a; generalize dx.toUInt16 = b
  have : a + d + b = a + b + d := by bv_decide
  rw [this]; generalize a + b = s; bv_decide
theorem spot_form (g x y dx dy : UInt8) (l : 0x20 ≤ y + dy) (h : y + dy < 0xF0) : spotOf g x y dx dy = cellIn (probeCol g x dx) (((y + dy) &&& 0xF0) - 0x20).toUInt16 := by
  obtain ⟨a, b⟩ := row_facts _ l h
  have f := (cell_facts _ _ (col_lt g x dx) a b).2.2.2
  unfold spotOf; rw [low_form]
  have : cellIn (probeCol g x dx) 0 + (((y + dy) &&& 0xF0) - 0x20).toUInt16 = cellIn (probeCol g x dx) (((y + dy) &&& 0xF0) - 0x20).toUInt16 := by
    unfold cellIn; generalize (((y + dy) &&& 0xF0) - 0x20).toUInt16 = v; simp only [UInt16.add_zero]
  rw [this, f]
/-- **Moving him and the columns, the probe reads the same cell.** -/
theorem spot_slide (d : UInt16) (g x y dx dy : UInt8) (w : d &&& (0xF : UInt16) = 0) (l : 0x20 ≤ y + dy) (h : y + dy < 0xF0) :
    inside (spotOf (hi (word g x + d)) (lo (word g x + d)) y dx dy) = true ∧ back d (spotOf (hi (word g x + d)) (lo (word g x + d)) y dx dy) = spotOf g x y dx dy := by
  obtain ⟨a, b⟩ := row_facts _ l h
  rw [spot_form _ _ _ _ _ l h, spot_form _ _ _ _ _ l h]
  obtain ⟨f1, f2, f3, _⟩ := cell_facts _ _ (col_lt (hi (word g x + d)) (lo (word g x + d)) dx) a b
  exact ⟨f1, by unfold back; rw [f2, f3, col_slide d g x dx w]⟩

theorem tile_slide (w : d &&& (0xF : UInt16) = 0) {k : UInt8} (l : 0x20 ≤ q 0xCE + bbYAdd cart k) (h : q 0xCE + bbYAdd cart k < 0xF0) : bbTile cart (slide d q) 0 k = bbTile cart q 0 k := by
  obtain ⟨a, b⟩ := spot_slide d (q 0x6D) (q 0x86) (q 0xCE) (bbXAdd cart k) (bbYAdd cart k) w l h
  rw [tile_spot, tile_spot, slide_page, slide_x, slide_stays (i := 0xCE) (by decide), slide_in a, b]

/-! ## The collision's closed forms -/

/-- His height and size as the collision has them: `y` is the box of `bgcY`, on dry land. -/
structure Posed (q : Ram) (y : UInt8) : Prop where
  size : q 0x754 ≤ 1
  crouch : q 0x714 = 0 ∨ q 0x754 = 0
  box : y = bif q 0x714 != 0 || q 0x754 != 0 then 2 else 0
  low : q 0xCE < 0xCF

theorem Posed.two {y : UInt8} (h : Posed q y) : y = 0 ∨ y = 2 := by
  rw [h.box]; cases (q 0x714 != 0 || q 0x754 != 0) <;> simp
theorem in_rows (y : UInt8) (h : y < 0xCF) : (0x20 ≤ y + 0x20 ∧ y + 0x20 < 0xF0) ∧ (8 ≤ y → 0x20 ≤ y + 0x18 ∧ y + 0x18 < 0xF0) ∧ (0x20 ≤ y → (0x20 ≤ y + 4 ∧ y + 4 < 0xF0) ∧ 0x20 ≤ y + 8 ∧ y + 8 < 0xF0) ∧
    (0x10 ≤ y → 0x20 ≤ y + 0x12 ∧ y + 0x12 < 0xF0) ∧ (0x20 ≤ y → 8 ≤ y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

variable {y : UInt8} (w : d &&& (0xF : UInt16) = 0)
include w

theorem feet_slide (h : Posed q y) : footTileL cart (slide d q) y = footTileL cart q y ∧ footTileR cart (slide d q) y = footTileR cart q y := by
  have a := of_decide_eq_true (List.all_eq_true.1 adders0 y (box_mem h.two))
  have b := (in_rows _ h.low).1
  exact ⟨tile_slide w (by rw [a.2.1.2]; exact b.1) (by rw [a.2.1.2]; exact b.2), tile_slide w (by rw [a.2.2.1.2]; exact b.1) (by rw [a.2.2.1.2]; exact b.2)⟩
theorem foot_tile_slide (h : Posed q y) : footTile cart (slide d q) y = footTile cart q y := by
  unfold footTile; rw [(feet_slide w h).1, (feet_slide w h).2]
omit w in
theorem probed_slide : headProbed cart (slide d q) = headProbed cart q := by
  unfold headProbed; rw [slide_stays (i := 0x754) (by decide), slide_stays (i := 0x714) (by decide), slide_stays (i := 0xCE) (by decide)]
/-- Where his head is looked at. -/
theorem head_tile_slide (h : Posed q y) (p : headProbed cart q = true) : headTile cart (slide d q) y = headTile cart q y := by
  have a := of_decide_eq_true (List.all_eq_true.1 adders0 y (box_mem h.two))
  have b := in_rows _ h.low
  have p := of_decide_eq_true p
  obtain ⟨e0, e1⟩ := extent
  by_cases z : (q 0x714 != 0 || q 0x754 != 0) = true
  · rw [index_one _ _ h.size h.crouch z, e1] at p
    have e : y = 2 := by rw [h.box, z]; rfl
    subst e
    exact tile_slide w (by rw [a.1.2]; exact (b.2.2.2.1 p).1) (by rw [a.1.2]; exact (b.2.2.2.1 p).2)
  · have z : (q 0x714 != 0 || q 0x754 != 0) = false := by simpa using z
    rw [index_zero _ _ z, e0] at p
    have e : y = 0 := by rw [h.box, z]; rfl
    subst e
    exact tile_slide w (by rw [a.1.2]; exact (b.2.2.1 p).1.1) (by rw [a.1.2]; exact (b.2.2.1 p).1.2)

theorem head_slide (h : Posed q y) : headBlocked cart (slide d q) y = headBlocked cart q y ∧ headBumps cart (slide d q) y = headBumps cart q y ∧ headSpeed cart (slide d q) y = headSpeed cart q y ∧
    headCoin cart (slide d q) y = headCoin cart q y ∧ headHit cart (slide d q) y = headHit cart q y := by
  have k9 : slide d q 0x9F = q 0x9F := slide_stays (by decide)
  have kc : slide d q 0xCE = q 0xCE := slide_stays (by decide)
  have ke : slide d q 0x74E = q 0x74E := slide_stays (by decide)
  have k8 : slide d q 0x784 = q 0x784 := slide_stays (by decide)
  cases p : headProbed cart q
  · have p' : headProbed cart (slide d q) = false := probed_slide.trans p
    simp only [headSpeed, headBumps, headHit, headBlocked, headCoin, p, p', k9, Bool.false_and, and_self]
  · have p' : headProbed cart (slide d q) = true := probed_slide.trans p
    simp only [headSpeed, headBumps, headHit, headBlocked, headCoin, p, p', k9, kc, ke, k8, head_tile_slide w h p, and_self]

/-- **All that the check of head and feet decides.** -/
theorem foot_says (h : Posed q y) : footSolid cart (slide d q) y = footSolid cart q y ∧ lands cart (slide d q) y = lands cart q y ∧ impeded cart (slide d q) y = impeded cart q y ∧
    springHold cart (slide d q) y = springHold cart q y ∧ footCoin cart (slide d q) y = footCoin cart q y ∧ footAxeAt cart (slide d q) y = footAxeAt cart q y ∧
    pipeEntryAt cart (slide d q) y = pipeEntryAt cart q y ∧ springLand cart (slide d q) y = springLand cart q y := by
  have kc : slide d q 0xCE = q 0xCE := slide_stays (by decide)
  have ke : slide d q 0x70E = q 0x70E := slide_stays (by decide)
  have kb : slide d q 0x0B = q 0x0B := slide_stays (by decide)
  have t := foot_tile_slide w h
  have l := feet_slide w h
  have s := (head_slide w h).2.2.1
  simp only [springLand, pipeEntryAt, footAxeAt, footCoin, springHold, footStop, impeded, lands, footSolid, footProbed, t, l.1, l.2, s, kc, ke, kb, and_self]

#print axioms foot_says
end Smb.Level.Surface.Mast
