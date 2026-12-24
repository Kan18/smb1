import Smb.Level.Surface.PolePast

/-!
# What the collision leaves of his fall, for `BriskTick`

* `Collided.eases`: behind any collision that leaves him in normal control his height and speed are as they were, or `$9F` is 0, 1 or `$FE` (he has landed, or bumped his head, or broken a brick).
* Beside the block, at `$CE` from `$A0` to `$B4` and left of pixel 3160 his head is free (`head_free`), and in the first 5 pixels of the block's row he lands if and only if he is at pixel 3156 or
  further right (`foot_here`, `foot_there`).
* `holds_over`: `PolePast.holds_above` with one cell of the pole as its premise.
-/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def fall4 : List UInt16 := [0xCE, 0x416, 0x9F, 0x433]
/-- As it was, or he was stopped. -/
def Eases (r x : Ram) : Prop := (∀ i ∈ fall4, x i = r i) ∨ x 0x9F = 0 ∨ x 0x9F = 1 ∨ x 0x9F = 0xFE

theorem Eases.kept {r x y : Ram} (h : Eases r x) (e : ∀ i ∈ fall4, y i = x i) : Eases r y := by
  rcases h with h | h
  · exact .inl fun i hi => (e i hi).trans (h i hi)
  · right; rw [e _ (by decide)]; exact h

theorem collides_eases {r r' : Ram} (t : Trip false true flying (effs2 Falling.collides) r r') : Eases r r' ∨ r' 0x0E = 4 := by
  have still {a b : Ram} (s : flying.Still a b) (h : Eases r a) : Eases r b := h.kept (still_cells s (by native_decide))
  have go {j : Station late} {js : List (Station late)} {x : Ram} (hj : j.2.2 = flying) (o : j.1 = .opt) (ef : ∀ a b, j.2.1.eff a b → Eases r a → Eases r b)
      (next : ∀ {x}, Trip false true flying (effs2 js) x r' → Eases r x → Eases r r' ∨ r' 0x0E = 4)
      (t : Trip false true flying (effs2 (j :: js)) x r') (h : Eases r x) : Eases r r' ∨ r' 0x0E = 4 := by
    rcases t with ⟨_, t⟩ | ⟨e, _⟩ | ⟨a, b, s, e, t⟩
    · exact next t h
    · rw [o] at e; cases e
    · have t : Trip false true j.2.2 (effs2 js) b r' := t
      rw [hj] at t
      exact next t (ef a b e (still s h))
  have mark {a b : Ram} (e' : b = a) (h : Eases r a) : Eases r b := e' ▸ h
  have up {w : List (UInt16 × UInt16)} {v : UInt8} (hv : v = 0 ∨ v = 1 ∨ v = 0xFE) {a b : Ram} (d : Did (upFam w v) a b) : Eases r b := by
    obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, _⟩ := d
    obtain rfl := List.mem_singleton.1 hF
    obtain rfl := List.mem_singleton.1 hq
    obtain rfl := List.mem_singleton.1 hl
    have e : b 0x9F = v := by simpa [VS.mem] using post (0x9F, .set [v]) (List.mem_singleton.2 rfl)
    right; rw [e]; exact hv
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t (.inl fun _ _ => rfl)
  refine go rfl rfl (fun a b e h => up (w := one9F) (v := 1) (by decide) e) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => up (w := blockW) (v := 0) (by decide) e) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => up (w := one9F) (v := 0xFE) (by decide) e) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => ?_) (fun t h => ?_) t h
  · obtain ⟨F, hF, _, _, _, _, same⟩ : Did latePower a b := e
    obtain rfl := List.mem_singleton.1 hF
    exact h.kept fun i hi => same i (by revert i; decide) (by revert i; decide)
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => ?_) (fun t h => ?_) t h
  · obtain ⟨F, hF, q, hq, _, ⟨l, hl, post⟩, _⟩ : Did landFam a b := e
    obtain rfl := List.mem_singleton.1 hF
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hq
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hl
    exact .inr (.inl (by simpa [VS.mem] using post (0x9F, .set [0]) (by simp)))
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => h.kept fun i hi => (show Push.Pushed a b from e).1 i (by revert i; decide)) (fun t h => ?_) t h
  refine go rfl rfl (fun a b e h => mark e h) (fun t h => ?_) t h
  rcases Trip.opt t with t | ⟨a, b, s, e, t⟩
  · exact .inl (still t.2 h)
  · right
    obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ : Did poleFam a b := e
    obtain rfl := List.mem_singleton.1 hF
    obtain rfl := List.mem_singleton.1 hq
    obtain rfl := List.mem_singleton.1 hl
    rw [t.2.1 0x0E List.mem_cons_self]
    simpa [VS.mem] using k (0x0E, .set [4]) (List.mem_singleton.2 rfl)

theorem Collided.eases {q e : Ram} (C : Collided q e) (e8 : e 0x0E = 8) : Eases q e := by
  obtain ⟨d, t, s⟩ := C
  rcases collides_eases t with w | w
  · exact w.kept (still_cells s (by native_decide))
  · rcases Steer.glide_mode s with g | g
    · rw [e8, w] at g; cases g
    · rw [e8] at g; cases g

#print axioms Collided.eases
end Smb.Level.Surface.Falling

namespace Smb.Level.Surface.Steer
open Smb Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.FrontOf Smb.Level.Surface.Soon
set_option maxRecDepth 12000

variable {q r : Ram}

/-! ## By the pole -/

private theorem box_of {x y : UInt8} {a b c d : Nat} (x1 : a ≤ x.toNat) (x2 : x.toNat < a + b) (y1 : c ≤ y.toNat) (y2 : y.toNat < c + d) :
    ∃ i ∈ List.range b, ∃ j ∈ List.range d, x = (a + i).toUInt8 ∧ y = (c + j).toUInt8 :=
  ⟨x.toNat - a, List.mem_range.2 (by omega), y.toNat - c, List.mem_range.2 (by omega), by rw [show a + (x.toNat - a) = x.toNat by omega]; exact UInt8.ofNat_toNat.symm,
    by rw [show c + (y.toNat - c) = y.toNat by omega]; exact UInt8.ofNat_toNat.symm⟩

private theorem head_table : ((List.range 24).all fun i => (List.range 21).all fun j => ([4, 0x12] : List UInt8).all fun hd => tileAt (0x40 + i).toUInt8 (0xA0 + j).toUInt8 8 hd == 0) = true := by
  native_decide
private theorem foot_table : ((List.range 20).all fun i => (List.range 16).all fun j => poleFoot (0x40 + i).toUInt8 (0xA0 + j).toUInt8 == 0) = true := by native_decide
private theorem top_table : ((List.range 4).all fun i => poleFoot (0x54 + i).toUInt8 0xA0 != 0) = true := by native_decide

/-- Left of pixel 3160 there is nothing over his head. -/
theorem head_free {x y vy hd : UInt8} (x1 : 0x40 ≤ x) (x2 : x < 0x58) (y1 : 0xA0 ≤ y) (y2 : y ≤ 0xB4) (h : hd = 4 ∨ hd = 0x12) : poleHead x y vy hd = vy := by
  have a := UInt8.le_iff_toNat_le.1 x1; have b := UInt8.lt_iff_toNat_lt.1 x2; have c := UInt8.le_iff_toNat_le.1 y1; have d := UInt8.le_iff_toNat_le.1 y2
  simp only [show (0x40 : UInt8).toNat = 64 from rfl, show (0x58 : UInt8).toNat = 88 from rfl, show (0xA0 : UInt8).toNat = 160 from rfl, show (0xB4 : UInt8).toNat = 180 from rfl] at a b c d
  obtain ⟨i, hi, j, hj, rfl, rfl⟩ := box_of (a := 0x40) (b := 24) (c := 0xA0) (d := 21) a (by omega) c (by omega)
  have t := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 head_table i hi) j hj) hd (by rcases h with rfl | rfl <;> decide)
  unfold poleHead poleBump
  rw [show tileAt _ _ 8 hd = 0 from by simpa using t]; rfl

/-- Left of pixel 3156 he does not land on the block. -/
theorem foot_here {x y vy hd : UInt8} (x1 : 0x40 ≤ x) (y1 : 0xA0 ≤ y) (y2 : y < 0xB0) (l : poleLands x y vy hd = true) : 0x54 ≤ x ∧ y < 0xA5 := by
  unfold poleLands poleSolid at l
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at l
  refine ⟨UInt8.not_lt.1 fun x2 => l.1.1 ?_, by have := l.2; bv_decide⟩
  have a := UInt8.le_iff_toNat_le.1 x1; have b := UInt8.lt_iff_toNat_lt.1 x2; have c := UInt8.le_iff_toNat_le.1 y1; have d := UInt8.lt_iff_toNat_lt.1 y2
  simp only [show (0x40 : UInt8).toNat = 64 from rfl, show (0x54 : UInt8).toNat = 84 from rfl, show (0xA0 : UInt8).toNat = 160 from rfl, show (0xB0 : UInt8).toNat = 176 from rfl] at a b c d
  obtain ⟨i, hi, j, hj, rfl, rfl⟩ := box_of (a := 0x40) (b := 20) (c := 0xA0) (d := 16) a (by omega) c (by omega)
  simpa using List.all_eq_true.1 (List.all_eq_true.1 foot_table i hi) j hj

/-- On its top from pixel 3156 on he stands. -/
theorem foot_there {x hd : UInt8} (x1 : 0x54 ≤ x) (x2 : x < 0x58) (h : hd = 4 ∨ hd = 0x12) : poleLands x 0xA0 0 hd = true := by
  have a := UInt8.le_iff_toNat_le.1 x1; have b := UInt8.lt_iff_toNat_lt.1 x2
  simp only [show (0x54 : UInt8).toNat = 84 from rfl, show (0x58 : UInt8).toNat = 88 from rfl] at a b
  have t := List.all_eq_true.1 top_table (x.toNat - 0x54) (List.mem_range.2 (by omega))
  rw [show (0x54 + (x.toNat - 0x54)).toUInt8 = x by rw [show 0x54 + (x.toNat - 0x54) = x.toNat by omega]; exact UInt8.ofNat_toNat] at t
  unfold poleLands poleSolid
  rw [head_free (UInt8.le_trans (by decide) x1) x2 (by decide) (by decide) h, t]; decide

/-- In the first 5 pixels of the row nothing pushes him, at any of the columns. -/
theorem side_none (x : UInt8) (a : 0x40 ≤ x) (b : x < 0x73) (y v vy md hd sd : UInt8) (y1 : 0xA0 ≤ y) (y2 : y < 0xA5) (h : (hd = 4 ∧ sd = 8) ∨ (hd = 0x12 ∧ sd = 0x18)) :
    poleX x y v vy md hd sd = x := by
  have stops : poleStops x y vy hd = false := by unfold poleStops; rw [(row_no y y1 y2).1, Bool.and_false]
  have low : 0xA0 ≤ poleY x y vy hd ∧ poleY x y vy hd < 0xA5 := by
    unfold poleY; cases poleLands x y vy hd
    · exact ⟨y1, y2⟩
    · exact ⟨by show 0xA0 ≤ y &&& 0xF0; bv_decide, (row_no y y1 y2).2.1⟩
  have t : ((List.range 51).all fun i => (List.range 5).all fun j => ([8, 0x18] : List UInt8).all fun sd => poleSide (0x40 + i).toUInt8 (0xA0 + j).toUInt8 sd == 0) = true := by native_decide
  have side : poleSide x (poleY x y vy hd) sd = 0 := by
    revert low; generalize poleY x y vy hd = u; intro low
    have na := UInt8.le_iff_toNat_le.1 a; have nb := UInt8.lt_iff_toNat_lt.1 b
    have n1 := UInt8.le_iff_toNat_le.1 low.1; have n2 := UInt8.lt_iff_toNat_lt.1 low.2
    simp only [show (0x40 : UInt8).toNat = 64 from rfl, show (0x73 : UInt8).toNat = 115 from rfl, show (0xA0 : UInt8).toNat = 160 from rfl, show (0xA5 : UInt8).toNat = 165 from rfl] at na nb n1 n2
    obtain ⟨i, hi, j, hj, rfl, rfl⟩ := box_of (a := 0x40) (b := 51) (c := 0xA0) (d := 5) na (by omega) n1 (by omega)
    simpa using List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 t i hi) j hj) sd (by rcases h with h | h <;> rw [h.2] <;> decide)
  unfold poleX polePush; rw [stops, side]; rfl

/-- Higher up than `$A5` the collision by the pole leaves his place. -/
theorem hit_rests (s : Site q) (d : Soft4 q) (y2 : q 0xCE < 0xA5) : placeR (collided q) = placeR q := by
  rcases near_of s d with h | h
  · obtain ⟨hd, sd, k, b⟩ := h.behind
    unfold placeR
    rw [b.page, s.page, b.keep 0x400 (by decide), b.x, side_none _ s.x1 s.x3 _ _ _ _ _ _ h.y1 y2 k]
  · unfold placeR
    rw [above_same h (by decide) (by decide) (by decide), above_same h (by decide) (by decide) (by decide), above_same h (by decide) (by decide) (by decide)]

/-- **`holds_above`**, with the cell that his lower right side touches. -/
theorem holds_over (h : Smb.Level.Surface.Above q) (fl : q (cellAt (q 0x86) (q 0xCE) 0x0D 0x18) ≠ 0) (x1 : 0x56 ≤ q 0x86) (x2 : q 0x86 ≤ 0x59) (y1 : 8 ≤ q 0xCE) : Holds q := by
  have b := h.beside
  have imp := h.air.2.2.quiet.2
  have k {i : UInt16} (e : (i == 0xEB) = false) (n : i ≠ 0x9F) (n1 : i ≠ 0x1D) (n4 : i ≠ 0x490) : sideInput q i = q i :=
    (side_eq _ _ _ e).trans ((h.air.2.2.keeps n).trans (bgcPre_other q n1 n4))
  have kc := k (i := 0xCE) (by decide) (by decide) (by decide) (by decide)
  have kx := k (i := 0x86) (by decide) (by decide) (by decide) (by decide)
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 _ (box_mem b.box))
  have t6 : sideTile cart (sideInput q) 6 ≠ 0 := by
    unfold sideTile
    rw [b.eb, tile_cell b.page, ad.2.2.2.2.2.2.1, ad.2.2.2.2.2.2.2, kc, kx]
    obtain ⟨c1, _⟩ := cell_six (q 0x86) (q 0xCE) x1 x2 y1 h.y
    obtain ⟨o1, o2, o3, o4⟩ := shaft_out _ c1
    rw [k o2 (fun e => absurd c1 (by rw [e]; decide)) o3 o4]
    exact fl
  have hp := probe_form (s := sideInput q) (by rw [kc]; exact y1) (by rw [kc]; exact (high_add _ h.y).2.2.2.2.1)
  have nz : (sideHitProbe cart (sideInput q) != 0) = true := by rw [hp]; exact probe_some (by simpa using t6)
  refine ⟨?_, ?_⟩
  · unfold onPole
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨imp, nz⟩, ?_⟩
    exact b.finds.resolve_left fun e => by rw [e] at nz; exact absurd nz (by decide)
  · unfold window; rw [kx]; exact window_at _ x1 x2

/-- The cell is in row 8 or 9 of the pole. -/
theorem over_cell (x y : UInt8) (x1 : 0x56 ≤ x) (x2 : x ≤ 0x59) (y1 : 0x97 ≤ y) (y2 : y < 0xA0) : cellAt x y 0x0D 0x18 = 0x586 ∨ cellAt x y 0x0D 0x18 = 0x596 := by
  unfold cellAt; bv_decide

/-- **At the pole's left side, from `$97` to `$A4`, he takes hold of it.** The map is `Base`: rows 8 and 9. -/
theorem holds_low (s : Site q) (d : Soft4 q) (x1 : 0x56 ≤ q 0x86) (x2 : q 0x86 ≤ 0x59) (y1 : 0x97 ≤ q 0xCE) (y2 : q 0xCE < 0xA5) : Holds q := by
  rcases near_of s d with h | h
  · exact holds_foot h x1 x2 y2
  · refine holds_over h ?_ x1 x2 (UInt8.le_trans (by decide) y1)
    rcases over_cell _ _ x1 x2 y1 h.y with e | e <;> rw [e, s.low _ (by decide)] <;> decide

#print axioms holds_low
end Smb.Level.Surface.Steer
