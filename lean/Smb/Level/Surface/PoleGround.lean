import Smb.Level.Surface.PoleNinth

/-!
# From the stairs to the pole he is not in the floor, and rises near it only behind a jump off it

`Footed r`, for `r` on the screen (`$B5` = 1): `Grounded r`, and if he rises at height `$A2` or more, his height and speed are of the first three frames of a jump off the
floor (`lifts`). `Footed.next`: one run keeps it, the movement and then the collision `collided`. Of the map it asks only for the floor under his left foot (`Under`, from
`Floor`), so stairs and pipes may stand on it. It starts anywhere above height `$A2` (`Footed.high`) or standing on the floor.

`collided_air`: on any map the collision lands him, ends his rise, or leaves height and speed alone.
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Routine Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Stride Smb.Level.Surface
open Smb.Level.Surface.Falling (Airy)
open Smb.Level.Surface.Round (Sane)
set_option maxRecDepth 12000

/-! ## The collision, on any map -/

def his4 : List UInt16 := [0x1D, 0xCE, 0x9F, 0x433]

theorem raw_form (r : Ram) {i : UInt16} (h : i ∈ his4) :
    bgcRaw r i = bif bgcGo r then footApply (bgcPre r) (bgcY (bgcPre r)) i else bgcPre r i := by
  have n : (i == 0x490 || i == 0x57 || i == 0x785 || i == 0x86 || i == 0x6D || i == 0) = false := by revert i; decide
  unfold bgcRaw
  cases bgcGo r
  · rfl
  · simp only [Bool.not_true, Bool.cond_false, Bool.cond_true]
    cases impeded cart (bgcPre r) (bgcY (bgcPre r))
    · simp only [Bool.cond_false]
      cases sideBlocks cart (bgcSideRam (bgcPre r) (bgcY (bgcPre r)))
      · rfl
      · exact impedeRam_other _ _ n
    · rfl

theorem collided_form (r : Ram) : (bgcGo r = false ∧ ∀ i ∈ his4, collided r i = bgcPre r i) ∨
    ∀ i ∈ his4, collided r i = footApply (bgcPre r) (bgcY (bgcPre r)) i := by
  by_cases o : onPole r = true
  · exact .inr fun i _ => by unfold collided; rw [ite_eq_left o]
  · have e {i : UInt16} (h : i ∈ his4) : collided r i = bgcRaw r i := by
      have w : bgcW.contains i = true := by revert i; decide
      unfold collided; rw [ite_eq_right o]; unfold bgcApply; rw [w]; rfl
    cases g : bgcGo r
    · exact .inl ⟨rfl, fun i h => by rw [e h, raw_form r h, g]; rfl⟩
    · exact .inr fun i h => by rw [e h, raw_form r h, g]; rfl

theorem collided_keep (r : Ram) {i : UInt16} (h : bgcW.contains i = false) (h1 : i ≠ 0x1D) (h2 : i ≠ 0x490) : collided r i = r i := by
  unfold collided; split
  · exact (footApply_other _ _ h).trans (bgcPre_other r h1 h2)
  · exact bgcApply_keep _ h

theorem foot_state (q : Ram) (y : UInt8) (s : springHold cart q y = false) {i : UInt16} (h : (i == 0x1D) = true) :
    footApply q y i = bif lands cart q y then 0 else q 0x1D := by
  unfold footApply; simp only [h, s, Bool.or_false, Bool.cond_true]
theorem foot_speed (q : Ram) (y : UInt8) : footApply q y 0x9F = bif lands cart q y then 0 else headSpeed cart q y := by
  cases L : lands cart q y <;> (unfold footApply; simp [L])
theorem foot_frac (q : Ram) (y : UInt8) {i : UInt16} (h1 : (i == 0x1D) = false) (h2 : (i == 0xCE) = false) (h3 : (i == 0x9F) = false) (h : (i == 0x433) = true) :
    footApply q y i = bif lands cart q y then 0 else q i := by
  unfold footApply; simp only [h1, h2, h3, h, Bool.true_or, Bool.cond_false, Bool.cond_true]

theorem foot_cells (q : Ram) (y : UInt8) (spring : q 0x70E = 0) :
    footApply q y 0x1D = (bif lands cart q y then 0 else q 0x1D) ∧ footApply q y 0x9F = (bif lands cart q y then 0 else headSpeed cart q y) ∧
      footApply q y 0x433 = (bif lands cart q y then 0 else q 0x433) :=
  ⟨foot_state q y (by unfold springHold; rw [spring]; simp) (by decide), foot_speed q y,
    foot_frac q y (by decide) (by decide) (by decide) (by decide)⟩

theorem head_cases (q : Ram) (y : UInt8) : headSpeed cart q y = q 0x9F ∨ (0x80 ≤ q 0x9F ∧ headSpeed cart q y = 1) := by
  unfold headSpeed
  cases b : headBumps cart q y
  · exact .inl rfl
  · refine .inr ⟨?_, rfl⟩
    unfold headBumps headBlocked at b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at b
    exact b.1.1.2

theorem cat_landed (a b : UInt8) : cat (a &&& 0xF0) b = cat a b &&& 0xF0FF := by simp only [cat]; bv_decide
theorem cat_bumped (a b : UInt8) : cat 1 b = 0x100 ||| (cat a b &&& 0xFF) := by simp only [cat]; bv_decide
theorem cat_up {a b : UInt8} (h : 0x80 ≤ a) : 0x8000 ≤ cat a b := by simp only [cat]; bv_decide
theorem cat_zero : cat 0 0 = 0 := by decide

theorem air_of {r v : Ram} {c w f : UInt8} (h1 : v 0xCE = c) (h2 : v 0x416 = r 0x416) (h3 : v 0x9F = w) (h4 : v 0x433 = f) (h5 : v 0x709 = r 0x709) (h6 : v 0x70A = r 0x70A) :
    airOf v = ⟨cat c (r 0x416), cat w f, r 0x709, r 0x70A⟩ := by
  unfold airOf; rw [h1, h2, h3, h4, h5, h6]

theorem landed_of (r : Ram) : landed (airOf r) = ⟨cat (r 0xCE &&& 0xF0) (r 0x416), cat 0 0, r 0x709, r 0x70A⟩ := by
  unfold landed airOf; rw [cat_landed, cat_zero]
theorem bumped_of (r : Ram) : bumped (airOf r) = ⟨cat (r 0xCE) (r 0x416), cat 1 (r 0x433), r 0x709, r 0x70A⟩ := by
  unfold bumped airOf; rw [cat_bumped (r 0x9F)]

/-- **On any map the collision lands him, ends his rise, or leaves height and speed alone.** -/
theorem collided_air {r : Ram} (live : r 0x716 = 0) (engine : r 0x0E = 8) (spring : r 0x70E = 0) :
    (collided r 0x1D = 0 ∧ airOf (collided r) = landed (airOf r)) ∨
      (collided r 0x1D ≠ 0 ∧ (airOf (collided r) = airOf r ∨ (0x8000 ≤ (airOf r).w ∧ airOf (collided r) = bumped (airOf r)))) := by
  have en : bgcEnter r = true := by unfold bgcEnter; rw [live, engine]; decide
  have o {i : UInt16} (h1 : i ≠ 0x1D) (h2 : i ≠ 0x490) : bgcPre r i = r i := bgcPre_other r h1 h2
  have k4 : collided r 0x416 = r 0x416 := collided_keep r (by decide) (by decide) (by decide)
  have k9 : collided r 0x709 = r 0x709 := collided_keep r (by decide) (by decide) (by decide)
  have kA : collided r 0x70A = r 0x70A := collided_keep r (by decide) (by decide) (by decide)
  have oC : bgcPre r 0xCE = r 0xCE := o (by decide) (by decide)
  have o9 : bgcPre r 0x9F = r 0x9F := o (by decide) (by decide)
  have o4 : bgcPre r 0x433 = r 0x433 := o (by decide) (by decide)
  have oE : bgcPre r 0x70E = 0 := (o (by decide) (by decide)).trans spring
  have pre := st_pre en
  rcases collided_form r with ⟨_, e⟩ | e
  · have e1 := e 0x1D (by decide)
    exact .inr ⟨fun z => pre (e1.symm.trans z), .inl (air_of ((e _ (by decide)).trans oC) k4 ((e _ (by decide)).trans o9) ((e _ (by decide)).trans o4) k9 kA)⟩
  · obtain ⟨c1, c2, c3⟩ := foot_cells (bgcPre r) (bgcY (bgcPre r)) oE
    have c4 := foot_CE (bgcPre r) (bgcY (bgcPre r))
    replace c1 := (e _ (by decide)).trans c1
    replace c2 := (e _ (by decide)).trans c2
    replace c3 := (e _ (by decide)).trans c3
    replace c4 := (e _ (by decide)).trans c4
    generalize lands cart (bgcPre r) (bgcY (bgcPre r)) = L at c1 c2 c3 c4
    cases L
    · rw [Bool.cond_false] at c1 c2 c3 c4
      refine .inr ⟨fun z => pre (c1.symm.trans z), ?_⟩
      rcases head_cases (bgcPre r) (bgcY (bgcPre r)) with h | ⟨up, h⟩
      · exact .inl (air_of (c4.trans oC) k4 (c2.trans (h.trans o9)) (c3.trans o4) k9 kA)
      · refine .inr ⟨cat_up (by rw [← o9]; exact up), ?_⟩
        rw [bumped_of]; exact air_of (c4.trans oC) k4 (c2.trans h) (c3.trans o4) k9 kA
    · rw [Bool.cond_true] at c1 c2 c3 c4
      refine .inl ⟨c1, ?_⟩
      rw [landed_of, ← oC]; exact air_of c4 k4 c2 c3 k9 kA

/-! ## The floor -/

/-- The cell of row 11 in the block buffer's column of the level's column `c`. -/
def floorCell (c : UInt16) : UInt16 := 0x5B0 + (c &&& 15) + (bif (c &&& (16 : UInt16)) == 0 then 0 else 0xD0)
/-- **The floor's upper row in columns `c0` to `c1`.** In the ROM: `$05B0 + c % 32`, for the odd pages `$0680 + c % 16`. -/
def Floor (c0 c1 : UInt16) (r : Ram) : Prop := ∀ c, c0 ≤ c → c ≤ c1 → r (floorCell c) = 0x54
/-- The column of his left foot. -/
def footCol (r : Ram) : UInt16 := (((r 0x6D).toUInt16 <<< 8 ||| (r 0x86).toUInt16) + 3) >>> 4
/-- If his feet are at the floor, there is floor under the left one. -/
def Under (r : Ram) : Prop := 0xB0 ≤ r 0xCE → r (floorCell (footCol r)) = 0x54

/-- `cellAt` on any page. -/
def cellOn (g x y dx dy : UInt8) : UInt16 :=
  (((0x05 : UInt16) <<< 8 ||| ((((((g + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4) |||
      ((dx + x) >>> 4)) &&& 0x0F) + (bif (((g + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4 |||
      ((dx + x) >>> 4)) >>> 4 == 0 then 0x00 else 0xD0)).toUInt16) + (((y + dy) &&& 0xF0) - 0x20).toUInt16) &&& 0x7FF

theorem foot_cell (g x y : UInt8) (y1 : 0xB0 ≤ y) (y2 : y ≤ 0xB4) : cellOn g x y 3 0x20 = floorCell (((g.toUInt16 <<< 8 ||| x.toUInt16) + 3) >>> 4) := by
  unfold cellOn floorCell; bv_decide

theorem left_tile {q : Ram} {yb : UInt8} (box : yb = 0 ∨ yb = 2) (y1 : 0xB0 ≤ q 0xCE) (y2 : q 0xCE ≤ 0xB4) : footTileL cart q yb = q (floorCell (footCol q)) := by
  have a := (of_decide_eq_true (List.all_eq_true.1 adders0 yb (box_mem box))).2.1
  have ex : bbXPos q 0 = q 0x86 := by unfold bbXPos; exact congrArg q (by decide)
  have ey : bbYPos q 0 = q 0xCE := by unfold bbYPos; exact congrArg q (by decide)
  have ep : bbPage q 0 = q 0x6D := by unfold bbPage; exact congrArg q (by decide)
  unfold footTileL bbTile
  refine congrArg q ?_
  unfold bbAddr bbLo bbRow bbColumn bbXSum footCol
  rw [ex, ey, ep, a.1, a.2]
  exact foot_cell (q 0x6D) (q 0x86) (q 0xCE) y1 y2

theorem low_nibble {y : UInt8} (y1 : 0xB0 ≤ y) (y2 : y ≤ 0xB4) : y < 0xCF ∧ y &&& 0x0F < 5 := by constructor <;> bv_decide
theorem down_head {v : UInt8} (h : v < 0x80) (k : 0x80 ≤ v) : False := by bv_decide

/-- **In the floor's first 4 pixels, on his way down, he lands.** -/
theorem floor_lands {r : Ram} (live : r 0x716 = 0) (engine : r 0x0E = 8) (spring : r 0x70E = 0) (dry : r 0x704 = 0) (screen : r 0xB5 = 1)
    (u : Under r) (y1 : 0xB0 ≤ r 0xCE) (s : Soft r) : collided r 0x1D = 0 := by
  have en : bgcEnter r = true := by unfold bgcEnter; rw [live, engine]; decide
  have o {i : UInt16} (h1 : i ≠ 0x1D) (h2 : i ≠ 0x490) : bgcPre r i = r i := bgcPre_other r h1 h2
  have low := low_nibble y1 s.1
  have go : bgcGo r = true := by unfold bgcGo; rw [en, screen, decide_eq_true low.1]; rfl
  have box : bgcY (bgcPre r) = 0 ∨ bgcY (bgcPre r) = 2 := by
    unfold bgcY; rw [o (i := 0x704) (by decide) (by decide), dry]
    cases (bgcPre r 0x714 != 0 || bgcPre r 0x754 != 0)
    · exact .inl rfl
    · exact .inr rfl
  have qc := o (i := 0xCE) (by decide) (by decide)
  have qe := (o (i := 0x70E) (by decide) (by decide)).trans spring
  have tl : footTileL cart (bgcPre r) (bgcY (bgcPre r)) = 0x54 := by
    rw [left_tile box (by rw [qc]; exact y1) (by rw [qc]; exact s.1)]
    have c : footCol (bgcPre r) = footCol r := by unfold footCol; rw [o (by decide) (by decide), o (by decide) (by decide)]
    have out (c : UInt16) : floorCell c ≠ 0x1D ∧ floorCell c ≠ 0x490 := by unfold floorCell; constructor <;> bv_decide
    rw [c, o (out _).1 (out _).2]; exact u y1
  have hs : headSpeed cart (bgcPre r) (bgcY (bgcPre r)) < 0x80 := by
    have q9 : bgcPre r 0x9F < 0x80 := by rw [o (by decide) (by decide)]; exact s.2 y1
    rcases head_cases (bgcPre r) (bgcY (bgcPre r)) with h | ⟨up, _⟩
    · rw [h]; exact q9
    · exact (down_head q9 up).elim
  have ft : footTile cart (bgcPre r) (bgcY (bgcPre r)) = 0x54 := by unfold footTile; rw [tl]; rfl
  have L : lands cart (bgcPre r) (bgcY (bgcPre r)) = true := by
    unfold lands footSolid footProbed
    simp only [ft, qc, qe, decide_eq_true low.1, decide_eq_true low.2, decide_eq_true hs]
    decide
  rcases collided_form r with ⟨g, _⟩ | e
  · rw [go] at g; cases g
  · rw [e _ (by decide), (foot_cells _ _ qe).1, L]; rfl

/-! ## One run -/

/-- **On the screen he is not in the floor, and rises near it only behind a jump off it.** Above the screen (`$B5` = 0) `$CE` says nothing about the floor. -/
structure Footed (r : Ram) : Prop where
  ground : r 0xB5 = 1 → Grounded r
  lift : r 0xB5 = 1 → Rising r → airOf r ∈ lifts

/-- Above `$A2` there is nothing to show: a start on the stairs or on the pipe. -/
theorem Footed.high {r : Ram} (h : r 0xB5 = 1 → (airOf r).p < 0xA200) : Footed r :=
  ⟨fun o => ⟨fun _ => by have := h o; generalize (airOf r).p = p at *; bv_decide, fun _ => by have := h o; generalize (airOf r).p = p at *; bv_decide⟩,
    fun o k => (u16_absurd (h o) k.2.2).elim⟩

/-- Standing on the floor. -/
theorem Footed.stands {r : Ram} (h : r 0x1D = 0) (f : (airOf r).p < 0xB100) : Footed r :=
  ⟨fun _ => ⟨fun k => absurd h k, fun _ => f⟩, fun _ k => absurd h k.1⟩

/-- Not rising near the floor: `Grounded` is enough. So it starts again a few frames behind a stomp. -/
theorem Footed.again {r : Ram} (g : r 0xB5 = 1 → Grounded r) (n : ¬ Rising r) : Footed r := ⟨g, fun _ k => absurd k n⟩

/-- **One run that is not paused**, wherever he is: from his routine in `r` over the collision in `q` to his routine in the next one, in `r'`. Behind the collision he
may stomp an enemy. -/
structure Step (r q r' : Ram) : Prop where
  sink : Sink r q
  moves : r 0xB5 = 1 → Moves r
  air : Airy r
  live : q 0x716 = 0
  engine : q 0x0E = 8
  spring : q 0x70E = 0
  dry : q 0x704 = 0
  /-- Floor under his left foot, if he comes that low. -/
  floor : Under q
  /-- The collision is `collided`, and nothing behind it touches his height. -/
  tall : ∀ i ∈ ([0x1D, 0xCE, 0x416] : List UInt16), r' i = collided q i
  page : r' 0xB5 = q 0xB5

/-- The same without a stomp. -/
structure Run (r q r' : Ram) : Prop extends Step r q r' where
  calm : ∀ i ∈ ([0x9F, 0x433, 0x709, 0x70A] : List UInt16), r' i = collided q i

theorem Run.air_eq {r q r' : Ram} (g : Run r q r') : airOf r' = airOf (collided q) := airOf_congr fun i hi => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact g.tall _ (by decide)
  · exact g.tall _ (by decide)
  · exact g.calm _ (by decide)
  · exact g.calm _ (by decide)
  · exact g.calm _ (by decide)
  · exact g.calm _ (by decide)

variable {r q r' : Ram}

theorem page_low {h c m : UInt8} (k : h ≤ 1) (n : h ≠ 1) : high24 h c m < 0x810000 := by unfold high24; bv_decide
theorem tall_cat {h c m : UInt8} (k : h = 1) : high24 h c m = 0x810000 + (cat c m).toUInt32 := by unfold high24 cat; bv_decide
theorem drop_low (a b : UInt32) (p : UInt16) (h : a < 0x810000) (s : b ≤ a + 0x600) (e : b = 0x810000 + p.toUInt32) : p < 0x600 := by bv_decide

/-- Coming onto the screen from above he is in its first 6 pixels. -/
theorem Sink.enters (s : Sink r q) (n : r 0xB5 ≠ 1) (one : q 0xB5 = 1) : (airOf q).p < 0x600 :=
  drop_low (tall r) (tall q) _ (page_low s.page n) s.step (tall_cat one)

/-- What a jump off a row gives near the floor. -/
theorem leap_low_lift {p : UInt16} (row : p &&& 0xF00 = 0) (p5 : 0x500 ≤ p) (f : p < 0xB100) (xa : UInt8) (h : 0xA200 ≤ (airMove (leap p xa) false).p) :
    airMove (leap p xa) false ∈ lifts := by
  have one {a : AirS} (k : a ∈ f1 :: s1) : a ∈ lifts := List.mem_append_left _ (List.mem_append_left _ k)
  rcases u16_split p 0xB000 with k | k
  · rcases u16_split p 0xA500 with j | j
    · have := (leap_nat xa.toNat xa.toNat_lt).2
      rw [show xa.toNat.toUInt8 = xa from UInt8.ofNat_toNat] at this
      exact (u16_absurd (quick_leap p _ p5 j this) h).elim
    · exact (row_a5 row j k).elim
  · have := leap_floor k f xa
    split at this
    · rw [this]; exact one List.mem_cons_self
    · exact one (List.mem_cons_of_mem _ this)

theorem lifts_next {a b : AirS} (l : a ∈ lifts) (up : 0x8000 ≤ a.w) (hi : airHigh a = true) (h : b ∈ airWays a) (high : 0xA200 ≤ b.p) : b ∈ lifts := by
  rcases List.mem_append.1 l with l | l
  · rcases List.mem_append.1 l with l | l
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, l, h⟩))
    · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨a, l, h⟩)
  · -- behind the third frame he is above `$A2`
    have third : ∀ a ∈ ((f1 :: s1).flatMap airWays).flatMap airWays, airHigh a = true → a.p + a.w < 0xA200 := by native_decide
    have := third a l hi
    rw [← way_p h] at this
    exact (u16_absurd this high).elim

/-- **The movement**: at most 4 pixels into the floor, and there on his way down. -/
theorem Step.sinks (g : Step r q r') (h : r 0xB5 = 1 → Grounded r) (one : q 0xB5 = 1) :
    (airOf q).p < 0xB500 ∧ (0xB000 ≤ (airOf q).p → (airOf q).w < 0x8000) := by
  by_cases o : r 0xB5 = 1
  · obtain ⟨y, _, mv⟩ := presses_at (g.moves o) g.sink.move one
    exact soft_air (c := footOf r) g.air.fair g.air.row ⟨(h o).air, (h o).floor⟩ mv
  · have := g.sink.enters o one
    generalize airOf q = b at *
    refine ⟨by generalize b.p = p at *; bv_decide, fun k => ?_⟩
    generalize b.p = p at *; exfalso; bv_decide

/-- Behind it he rises near the floor only from a jump off it. -/
theorem Step.lifts (g : Step r q r') (h : Footed r) (one : q 0xB5 = 1) (up : 0x8000 ≤ (airOf q).w) (high : 0xA200 ≤ (airOf q).p) : airOf q ∈ lifts := by
  by_cases o : r 0xB5 = 1
  · obtain ⟨y, _, mv⟩ := presses_at (g.moves o) g.sink.move one
    have G := h.ground o
    have L := h.lift o
    generalize airOf q = b at *
    generalize placeR q = m at mv
    cases mv with
    | ground _ s _ => exact (u16_absurd (by rw [show (footOf r).air.w = 0 from (g.air.row s).2]; decide) up).elim
    | jump _ _ s _ p5 _ => exact leap_low_lift (g.air.row s).1 p5 (G.floor s) _ high
    | flight _ _ s _ hi slow _ way =>
      by_cases d : (footOf r).air.w < 0x8000
      · exact (u16_absurd (down_way way hi (slow d)).2 up).elim
      · have up' := u16_dn d
        have hp : 0xA200 ≤ (footOf r).air.p := by
          have := up_way way hi d
          generalize (footOf r).air.p = p at *; generalize b.p = p' at *; bv_decide
        exact lifts_next (L ⟨s, up', hp⟩) up' hi way high
  · have := g.sink.enters o one
    generalize (airOf q).p = p at *; exfalso; bv_decide

theorem landed_p (p : UInt16) (h : p < 0xB500) : p &&& 0xF0FF < 0xB100 := by bv_decide

/-- **One run keeps `Grounded`, with or without a stomp.** -/
theorem Step.grounded (g : Step r q r') (h : r 0xB5 = 1 → Grounded r) (one' : r' 0xB5 = 1) : Grounded r' := by
  have one : q 0xB5 = 1 := g.page.symm.trans one'
  obtain ⟨m1, m2⟩ := g.sinks h one
  have ep : (airOf r').p = (airOf (collided q)).p := by
    show cat (r' 0xCE) (r' 0x416) = cat _ _; rw [g.tall _ (by decide), g.tall _ (by decide)]
  have es : r' 0x1D = collided q 0x1D := g.tall _ (by decide)
  rcases collided_air g.live g.engine g.spring with ⟨c, e⟩ | ⟨c, e⟩
  · exact ⟨fun n => absurd (es.trans c) n, fun _ => by rw [ep, e]; exact landed_p _ m1⟩
  · refine ⟨fun _ => ?_, fun z => absurd (es.symm.trans z) c⟩
    have p : (airOf (collided q)).p = (airOf q).p := by
      rcases e with e | ⟨_, e⟩ <;> rw [e]; rfl
    rw [ep, p]
    rcases u16_split (airOf q).p 0xB000 with k | k
    · exact k
    · have y1 : 0xB0 ≤ q 0xCE := by rw [← (cat_ge (q 0xCE) (q 0x416)).2.2.2.1]; exact k
      have soft : Soft q := ⟨cat_b5 _ _ m1, fun _ => by rw [← (cat_lt (q 0x9F) (q 0x433)).2.2.2]; exact m2 k⟩
      exact absurd (floor_lands g.live g.engine g.spring g.dry one g.floor y1 soft) c

/-- Rising near the floor behind the collision, he did so before it. -/
theorem Run.rises (g : Run r q r') (up : Rising r') : airOf r' = airOf q := by
  have es : r' 0x1D = collided q 0x1D := g.tall _ (by decide)
  rcases collided_air g.live g.engine g.spring with ⟨c, _⟩ | ⟨_, e | ⟨_, e⟩⟩
  · exact absurd (es.trans c) up.1
  · exact g.air_eq.trans e
  · have w := up.2.1
    rw [g.air_eq, e] at w
    have : (bumped (airOf q)).w = 0x100 ||| ((airOf q).w &&& 0xFF) := rfl
    rw [this] at w; generalize (airOf q).w = v at *; exfalso; bv_decide

/-- **One run without a stomp keeps both.** -/
theorem Footed.next (h : Footed r) (g : Run r q r') : Footed r' := by
  refine ⟨g.toStep.grounded h.ground, fun one' up => ?_⟩
  have e := g.rises up
  have hu := up.2
  rw [e] at hu ⊢
  exact g.toStep.lifts h (g.page.symm.trans one') hu.1 hu.2

#print axioms collided_air
#print axioms floor_lands
#print axioms Step.grounded
#print axioms Footed.next
end Smb.Level.Surface.Soon
