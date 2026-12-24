import Smb.Level.Surface.RoverTick
import Smb.Level.Surface.PoleFront

/-!
# Nobody passes the pole below its top: one collision, and one step

* `Whole r`: rows 0 to 9 of column 198 are not empty. The pole's ball is in row 0, so its top is the top of the row that a check at `$CE` = 8 reads.
* `holds_at`: at the middle 4 pixels of the pole's left side (3158 to 3161), on the screen, with `$CE` from 8 to `$A4`, he takes hold of the pole, whatever his size. The lower probe on his right does it:
  it is `$18` pixels below `$CE` for each of the three boxes, and it is run from `$CE` = 8 on.
* `Low c`: what keeps him in front of the pole at `$A5` or lower down, where the base block is. He is short of it, or it has just stopped him, or he is in the second frame of a fast jump.
* `Low.next`: a frame keeps it, or takes him higher up than `$A5`.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Exec.PoleBase (sv base push risesOn beside speedOkB fricOk speeds)
open Smb.Bound.Opening33 (X stepX stopped readX)
open Smb.Level.Surface.FrontOf Smb.Level.Surface.Soon
set_option maxRecDepth 12000

variable {q r : Ram}

/-! ## The collision -/

/-- **No gap in the pole**: its column has a tile in each of the rows 0 to 9. -/
def Whole (r : Ram) : Prop := ∀ a, shaft a = true → a &&& 0xF = 6 → r a ≠ 0

theorem cell_six (x y : UInt8) (x1 : 0x56 ≤ x) (x2 : x ≤ 0x59) (y1 : 8 ≤ y) (y2 : y < 0xA0) : shaft (cellAt x y 0x0D 0x18) = true ∧ cellAt x y 0x0D 0x18 &&& 0xF = 6 := by
  unfold shaft cellAt; constructor <;> bv_decide

theorem window_at (x : UInt8) (x1 : 0x56 ≤ x) (x2 : x ≤ 0x59) : (6 ≤ (x &&& 15) && (x &&& 15) < 10 : Bool) = true := by bv_decide

theorem probe_some {a b c d : Bool} (h : d = true) : (probeOf a b c d != 0) = true := by subst h; cases a <;> cases b <;> cases c <;> decide

theorem box_x (x : UInt8) (x1 : 0x56 ≤ x) (x2 : x ≤ 0x59) : 0x40 ≤ x ∧ x < 0x80 := by constructor <;> bv_decide

/-- In the pole's rows above its foot. -/
theorem holds_above (h : Smb.Level.Surface.Above q) (fl : Whole q) (x1 : 0x56 ≤ q 0x86) (x2 : q 0x86 ≤ 0x59) (y1 : 8 ≤ q 0xCE) : Holds q := by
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
    obtain ⟨c1, c2⟩ := cell_six (q 0x86) (q 0xCE) x1 x2 y1 h.y
    obtain ⟨o1, o2, o3, o4⟩ := shaft_out _ c1
    rw [k o2 (fun e => absurd c1 (by rw [e]; decide)) o3 o4]
    exact fl _ c1 c2
  have hp := probe_form (s := sideInput q) (by rw [kc]; exact y1) (by rw [kc]; exact (high_add _ h.y).2.2.2.2.1)
  have nz : (sideHitProbe cart (sideInput q) != 0) = true := by rw [hp]; exact probe_some (by simpa using t6)
  refine ⟨?_, ?_⟩
  · unfold onPole
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨imp, nz⟩, ?_⟩
    exact b.finds.resolve_left fun e => by rw [e] at nz; exact absurd nz (by decide)
  · unfold window; rw [kx]; exact window_at _ x1 x2

theorem foot_tiles_at (x y sd : UInt8) (x1 : 0x56 ≤ x) (x2 : x ≤ 0x59) (y1 : 0xA0 ≤ y) (y2 : y < 0xA5) (s : sd = 8 ∨ sd = 0x18) :
    upperHit (tileAt x y 2 sd) = false ∧ tileAt x y 2 0x18 = 0 ∧ upperHit (tileAt x y 0x0D sd) = false ∧ tileAt x y 0x0D 0x18 = 0x25 := by
  have t : ((List.range 4).all fun i => (List.range 5).all fun j => ([8, 0x18] : List UInt8).all fun sd => let x := 0x56 + i.toUInt8; let y := 0xA0 + j.toUInt8
      !upperHit (tileAt x y 2 sd) && tileAt x y 2 0x18 == 0 && !upperHit (tileAt x y 0x0D sd) && tileAt x y 0x0D 0x18 == 0x25) = true := by native_decide
  have ex : ∃ i ∈ List.range 4, x = 0x56 + i.toUInt8 := by
    have : x = 0x56 ∨ x = 0x57 ∨ x = 0x58 ∨ x = 0x59 := by bv_decide
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
  have ey : ∃ j ∈ List.range 5, y = 0xA0 + j.toUInt8 := by
    have : y = 0xA0 ∨ y = 0xA1 ∨ y = 0xA2 ∨ y = 0xA3 ∨ y = 0xA4 := by bv_decide
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
  obtain ⟨i, hi, rfl⟩ := ex
  obtain ⟨j, hj, rfl⟩ := ey
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 t i hi) j hj) sd (by rcases s with rfl | rfl <;> decide)
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem climb_25 : climbable 0x25 = true := by decide

theorem row_no (v : UInt8) (a : 0xA0 ≤ v) (b : v < 0xA5) : decide (5 ≤ v &&& 0x0F) = false ∧ v &&& 0xF0 < 0xA5 ∧ 8 ≤ v := by
  have : ¬ 5 ≤ v &&& 0x0F := by bv_decide
  exact ⟨decide_eq_false this, by bv_decide, by bv_decide⟩

/-- In the first 5 pixels of the base block's row his feet do not stop him. -/
theorem foot_free (h : Ready q) (y2 : q 0xCE < 0xA5) : impeded cart (bgcPre q) (bgcY (bgcPre q)) = false := by
  rw [h.states.1.stops, bgcPre_other q (i := 0xCE) (by decide) (by decide)]
  unfold poleStops
  rw [(row_no _ h.y1 y2).1, Bool.and_false]

theorem foot_low (h : Ready q) (y2 : q 0xCE < 0xA5) : sideInput q 0xCE < 0xA5 := by
  have e : sideInput q 0xCE = footApply (bgcPre q) (bgcY (bgcPre q)) 0xCE := sideRam_CE _ _
  rw [e, foot_CE, bgcPre_other q (i := 0xCE) (by decide) (by decide)]
  cases lands cart (bgcPre q) (bgcY (bgcPre q))
  · exact y2
  · exact (row_no _ h.y1 y2).2.1

theorem probe_six (a c : Bool) (ha : a = false) (hc : c = false) (t4 t6 : UInt8) (h4 : t4 = 0) (h6 : t6 = 0x25) : probeOf a (t4 != 0) c (t6 != 0) = 6 := by
  subst ha hc h4 h6; decide

/-- What the four probes at his sides read there. -/
theorem foot_sides (h : Ready q) (x1 : 0x56 ≤ q 0x86) (x2 : q 0x86 ≤ 0x59) (y2 : q 0xCE < 0xA5) :
    upperHit (sideTile cart (sideInput q) 3) = false ∧ sideTile cart (sideInput q) 4 = 0 ∧ upperHit (sideTile cart (sideInput q) 5) = false ∧ sideTile cart (sideInput q) 6 = 0x25 := by
  obtain ⟨ft, sd⟩ := h.states
  obtain ⟨sb, s6, s8, y1', y2', eb⟩ := sd (foot_free h y2)
  have low := foot_low h y2
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 _ (box_mem ft.box))
  have bx := box_small _ ft.box
  have rd {k dx dy : UInt8} (e : bbXAdd cart (bbOffset cart (bgcY (bgcPre q)) + k) = dx ∧ bbYAdd cart (bbOffset cart (bgcY (bgcPre q)) + k) = dy)
      (hx : dx ≤ 0x0D) (hy : dy ≤ 0x20) : sideTile cart (sideInput q) k = tileAt (q 0x86) (sideInput q 0xCE) dx dy := by
    unfold sideTile; rw [eb, ← s8]
    exact read0 sb s6 (by rw [s8]; exact h.x1) (by rw [s8]; exact h.x2) y1' (y_low _ y2') e.1 e.2 hx hy
  obtain ⟨t3, t4, t5, t6⟩ := foot_tiles_at (q 0x86) (sideInput q 0xCE) (sideDy (bgcY (bgcPre q))) x1 x2 y1' low (bx.2.2.2.imp (·.2) (·.2))
  exact ⟨(congrArg _ (rd ad.2.2.2.1 (by decide) bx.2.1)).trans t3, (rd ad.2.2.2.2.1 (by decide) (by decide)).trans t4,
    (congrArg _ (rd ad.2.2.2.2.2.1 (by decide) bx.2.1)).trans t5, (rd ad.2.2.2.2.2.2 (by decide) (by decide)).trans t6⟩

/-- In the first 5 pixels of the base block's row he lands on it, or rises past it; his sides find the pole. -/
theorem holds_foot (h : Ready q) (x1 : 0x56 ≤ q 0x86) (x2 : q 0x86 ≤ 0x59) (y2 : q 0xCE < 0xA5) : Holds q := by
  have imp := foot_free h y2
  obtain ⟨_, _, s8, y1', y2', _⟩ := h.states.2 imp
  obtain ⟨t3, t4, t5, t6⟩ := foot_sides h x1 x2 y2
  have hp := (probe_form (s := sideInput q) (row_no _ y1' (foot_low h y2)).2.2 (y_low _ y2')).trans
    (probe_six _ _ (by rw [t3, Bool.and_false]) (by rw [t5, Bool.and_false]) _ _ t4 t6)
  refine ⟨?_, ?_⟩
  · unfold onPole
    rw [imp, hp, t6, climb_25]; rfl
  · unfold window; rw [s8]; exact window_at _ x1 x2

/-- **At the middle of the pole's left side he takes hold of it**, small, big or crouching, from `$CE` = 8 to `$A4`. -/
theorem holds_at (s : Site q) (d : Soft4 q) (fl : Whole q) (x1 : 0x56 ≤ q 0x86) (x2 : q 0x86 ≤ 0x59) (y1 : 8 ≤ q 0xCE) (y2 : q 0xCE < 0xA5) : Holds q := by
  rcases near_of s d with h | h
  · exact holds_foot h x1 x2 y2
  · exact holds_above h fl x1 x2 y1

/-! ## What is carried -/

/-- **He is in front of the pole, or above it.** On the screen and higher up than `$A5` he is short of pixel 3158, or his `$CE` is less than 8; lower down he is as `FrontOf.Low` says. -/
structure Ahead (r : Ram) : Prop where
  over : r 0xB5 = 1 → r 0xCE < 0xA5 → 808448 ≤ placeR r → r 0xCE < 8
  low : r 0xB5 = 1 → Front (footOf r)

/-- **A frame does not take him past the pole below its top.** `r` before it, `r'` behind it: from in front of pixel 3162 he stays `Ahead`, or he is past it above the screen or at `$CE` < `$15`. -/
def Past (r r' : Ram) : Prop := Ahead r → placeR r < 809472 → (placeR r' < 809472 → Ahead r') ∧ (809472 ≤ placeR r' → r' 0xB5 = 0 ∨ r' 0xCE < 0x15)

theorem Ahead.alike {e : Ram} (h : Ahead r) (al : Alike r e) : Ahead e := by
  have ft : footOf e = footOf r := congrArg Spot.foot (spot_congr al.2)
  have p : placeR e = placeR r := congrArg Foot.p ft
  exact ⟨by rw [al.1, al.2 0xCE (by decide), p]; exact h.over, by rw [al.1, ft]; exact h.low⟩

theorem Past.alike {r e e' : Ram} (h : Past r e) (al : Alike e e') : Past r e' := by
  have p := place_same al.2
  intro a b
  obtain ⟨k1, k2⟩ := h a b
  exact ⟨fun q => (k1 (by omega)).alike al, by rw [p, al.1, al.2 0xCE (by decide)]; exact k2⟩

/-- Short of pixel 3153.5 nothing is asked: he does not come so far in one frame. -/
theorem past_short {e : Ram} (lo : placeR r < 807296) (h : placeR e ≤ placeR r + 640) : Past r e := fun _ _ =>
  ⟨fun _ => ⟨fun _ _ k => by omega, fun _ k => by have : placeR e = (footOf e).p := rfl; omega⟩, fun k => by omega⟩

/-- He starts so. -/
theorem ahead_short (lo : placeR r < 807936) : Ahead r := ⟨fun _ _ k => by omega, fun _ k => by have : placeR r = (footOf r).p := rfl; omega⟩

/-! ## From the start of the frame to the enemies -/

theorem side_small (x : UInt8) (a : 0x40 ≤ x) (b : x < 0x5A) (y v vy md hd sd : UInt8) (y1 : 0xA0 ≤ y) (y2 : y < 0xA5) (h : (hd = 4 ∧ sd = 8) ∨ (hd = 0x12 ∧ sd = 0x18)) :
    poleX x y v vy md hd sd = x := by
  have stops : poleStops x y vy hd = false := by unfold poleStops; rw [(row_no y y1 y2).1, Bool.and_false]
  have low : 0xA0 ≤ poleY x y vy hd ∧ poleY x y vy hd < 0xA5 := by
    unfold poleY; cases poleLands x y vy hd
    · exact ⟨y1, y2⟩
    · exact ⟨by show 0xA0 ≤ y &&& 0xF0; bv_decide, (row_no y y1 y2).2.1⟩
  have t : ((List.range 26).all fun i => (List.range 5).all fun j => ([8, 0x18] : List UInt8).all fun sd => poleSide (0x40 + i.toUInt8) (0xA0 + j.toUInt8) sd == 0) = true := by native_decide
  have side : poleSide x (poleY x y vy hd) sd = 0 := by
    revert low; generalize poleY x y vy hd = u; intro low
    have na := UInt8.le_iff_toNat_le.1 a; have nb := UInt8.lt_iff_toNat_lt.1 b
    have n1 := UInt8.le_iff_toNat_le.1 low.1; have n2 := UInt8.lt_iff_toNat_lt.1 low.2
    simp only [show (0x40 : UInt8).toNat = 64 from rfl, show (0x5A : UInt8).toNat = 90 from rfl, show (0xA0 : UInt8).toNat = 160 from rfl, show (0xA5 : UInt8).toNat = 165 from rfl] at na nb n1 n2
    have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 t (x.toNat - 64) (List.mem_range.2 (by omega))) (u.toNat - 160) (List.mem_range.2 (by omega))) sd
      (by rcases h with h | h <;> rw [h.2] <;> decide)
    have ex : 0x40 + (x.toNat - 64).toUInt8 = x := UInt8.toNat_inj.1 (by
      rw [UInt8.toNat_add, show (x.toNat - 64).toUInt8.toNat = (x.toNat - 64) % 256 from UInt8.toNat_ofNat', show (0x40 : UInt8).toNat = 64 from rfl]; omega)
    have eu : 0xA0 + (u.toNat - 160).toUInt8 = u := UInt8.toNat_inj.1 (by
      rw [UInt8.toNat_add, show (u.toNat - 160).toUInt8.toNat = (u.toNat - 160) % 256 from UInt8.toNat_ofNat', show (0xA0 : UInt8).toNat = 160 from rfl]; omega)
    rw [ex, eu] at this
    simpa using this
  unfold poleX polePush; rw [stops, side]; rfl

/-- Higher up than `$A5`, left of pixel 3162, or above the block's row, the collision leaves his place. -/
theorem hit_still (s : Site q) (d : Soft4 q) (y2 : q 0xCE < 0xA5) (x : q 0xCE < 0xA0 ∨ placeR q < 809472) : placeR (collided q) = placeR q := by
  rcases near_of s d with h | h
  · obtain ⟨hd, sd, k, b⟩ := h.behind
    have lt : placeR q < 809472 := x.resolve_left fun k => u8_absurd k h.y1
    have e : q 0x86 < 0x5A := UInt8.lt_iff_toNat_lt.2 (by
      unfold placeR at lt; rw [s.page] at lt
      simp only [show (0x0C : UInt8).toNat = 12 from rfl] at lt
      show (q 0x86).toNat < 90; omega)
    unfold placeR
    rw [b.page, s.page, b.keep 0x400 (by decide), b.x, side_small _ s.x1 e _ _ _ _ _ _ h.y1 y2 k]
  · unfold placeR
    rw [above_same h (by decide) (by decide) (by decide), above_same h (by decide) (by decide) (by decide), above_same h (by decide) (by decide) (by decide)]

theorem px_window (s : Site q) (a : 808448 ≤ placeR q) (b : placeR q < 809472) : 0x56 ≤ q 0x86 ∧ q 0x86 ≤ 0x59 := by
  unfold placeR at a b
  rw [s.page] at a b
  have := (q 0x400).toNat_lt
  simp only [show (0x0C : UInt8).toNat = 12 from rfl] at a b
  exact ⟨UInt8.le_iff_toNat_le.2 (by show 86 ≤ _; omega), UInt8.le_iff_toNat_le.2 (by show _ ≤ 89; omega)⟩

variable {s e : Ram} {c d : Plan.Core} {n : Nat}

theorem cat_low (y s : UInt8) : (y < 8 → cat y s < 0x800) ∧ (cat y s < 0x1500 → y < 0x15) := by unfold cat; constructor <;> intro h <;> bv_decide
theorem u8_le_lt {a b c : UInt8} (h : a ≤ b) (k : b < c) : a < c := by bv_decide

/-- **The collision by the pole**, if he does not take hold of it. -/
theorem Strides.past (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (V : Rove r) (p : AtPost c.p.ram) (fl : Whole c.p.ram) (br : r 0xB5 = 1 → Brisk (footOf r))
    (off : ¬ Holds c.p.ram) : Past r (collided c.p.ram) := by
  have h := x.steered.same
  obtain ⟨si, so⟩ := f.site m r8 h x.moved p
  have L := hit_lower si so
  have mo := f.moved m h x.moved
  have near := p.1.1
  have free : 808448 ≤ placeR c.p.ram → placeR c.p.ram < 809472 → c.p.ram 0xCE < 0xA5 → c.p.ram 0xCE < 8 := fun a b y => by
    obtain ⟨x1, x2⟩ := px_window si a b
    exact (u8_split _ _).resolve_right fun k => off (holds_at si so fl x1 x2 k y)
  intro A hi
  have high (y2 : c.p.ram 0xCE < 0xA5) (more : 809472 ≤ placeR c.p.ram → c.p.ram 0xCE < 0x15) :
      (placeR (collided c.p.ram) < 809472 → Ahead (collided c.p.ram)) ∧ (809472 ≤ placeR (collided c.p.ram) → collided c.p.ram 0xB5 = 0 ∨ collided c.p.ram 0xCE < 0x15) := by
    have e := hit_still si so y2 (by
      by_cases k : placeR c.p.ram < 809472
      · exact .inr k
      · exact .inl (UInt8.lt_trans (more (by omega)) (by decide)))
    rw [e]
    refine ⟨fun k => ⟨fun _ _ a => u8_le_lt L.2.2 (free (by omega) k y2), fun _ _ low => ?_⟩, fun k => .inr (u8_le_lt L.2.2 (more k))⟩
    refine (u8_absurd (u8_le_lt L.2.2 y2) ?_).elim
    rw [← (cat_ge (collided c.p.ram 0xCE) (collided c.p.ram 0x416)).2.1]; exact low
  by_cases one : s 0xB5 = 1
  · have one' : r 0xB5 = 1 := (h _ (by decide)).symm.trans one
    have es : footOf s = footOf r := h.foot
    obtain ⟨y, hx, mv⟩ := presses_at (f.moves m r8 h one) x.moved.agree p.2
    have mv := mv.treads
    have inv := (V.alike h.alike).inv one (f.air h) (by have : placeR s = placeR r := congrArg Foot.p es; omega)
    rw [es] at mv inv
    have ld : Lands y (placeR c.p.ram) (airOf c.p.ram) (footOf (collided c.p.ram)) := by
      rcases near_of si so with a | a
      · exact (collides a hx (footOf r)).1
      · exact (collides_above a hx (footOf r)).1
    rcases u8_split (c.p.ram 0xCE) 0xA5 with y2 | y2
    · refine high y2 fun k => ?_
      -- he was above the pole
      rcases u8_split (r 0xCE) 0xA5 with a | a
      · have up := A.over one' a (by omega)
        have : (airOf c.p.ram).p < 0x1500 := fall_little inv.2 ((cat_low _ _).1 up) mv
        exact (cat_low _ _).2 this
      · have := (A.low one').reach (by show 0xA500 ≤ cat _ _; rw [(cat_ge _ _).2.1]; exact a) inv.1.1 mv
        omega
    · have low : 0xA500 ≤ (airOf c.p.ram).p := by show 0xA500 ≤ cat _ _; rw [(cat_ge _ _).2.1]; exact y2
      obtain ⟨F, _, lt⟩ := (A.low one').next inv.1 inv.2 (br one') hi mv ld near low
      have lt : placeR (collided c.p.ram) < 809216 := lt
      refine ⟨fun _ => ⟨fun _ y3 _ => ?_, fun _ => F⟩, fun k => by omega⟩
      -- the collision does not lift him over `$A5`
      have k : 0xA500 ≤ (footOf (collided c.p.ram)).air.p := by
        rcases u16_split (airOf c.p.ram).p 0xB000 with b | b
        · by_cases w : (airOf c.p.ram).w < 0x8000
          · rw [(ld.sinks low b w).2]; exact low
          · rcases (ld.rises low b (u16_dn w)).2 with k | k
            · rw [k]; exact low
            · rw [k.1]; exact low
        · exact (u16_a8 (ld.floor b).2.1).2
      have k : 0xA500 ≤ cat (collided c.p.ram 0xCE) (collided c.p.ram 0x416) := k
      rw [(cat_ge _ _).2.1] at k
      exact (u8_absurd y3 k).elim
  · have ce := f.first m r8 h x.moved one p.2
    exact high (u8_le_lt ce (by decide)) fun _ => u8_le_lt ce (by decide)

#print axioms Strides.past
#print axioms holds_at
end Smb.Level.Surface.Steer
