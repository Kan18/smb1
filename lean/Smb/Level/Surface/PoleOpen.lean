import Smb.Level.Surface.PoleFooting

/-!
# The collision between the stairs and the pole

Pixels 3040 to 3135: the columns 190 to 196 his probes read hold nothing (`Empty`) but the floor (`Floor`). There the ROM's run of the collision ends in `collided`
(`open_run`), as `collision_run` says it by the pole, at any height down to 4 pixels in the floor.
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Abs Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 12000

/-- Rows 0 to 10 of columns 190 to 196 in the block buffer. -/
def empties (a : UInt16) : Bool :=
  (a &&& 0xFF00 == 0x500 && decide (a &&& 0xFF < 0xB0) && decide (a &&& 0xF ≤ 4)) || (decide (0x5D0 ≤ a) && decide (a < 0x680) && decide (0xE ≤ a &&& 0xF))
def Empty (r : Ram) : Prop := ∀ a, empties a = true → r a = 0

/-- Pixels 3040 to 3135. -/
def Between (g x : UInt8) : Prop := (g = 0x0B ∧ 0xE0 ≤ x) ∨ (g = 0x0C ∧ x < 0x40)

structure OpenAt (r : Ram) : Prop where
  empty : Empty r
  floor : Floor 190 196 r
  place : Between (r 0x6D) (r 0x86)
  low : r 0xCE ≤ 0xB4
  spring : r 0x70E = 0
  size : r 0x754 ≤ 1
  crouch : r 0x714 = 0 ∨ r 0x754 = 0
  dry : r 0x704 = 0
  screen : r 0xB5 = 1
  live : r 0x716 = 0
  engine : r 0x0E = 8

theorem tile_on (q : Ram) (k : UInt8) : bbTile cart q 0 k = q (cellOn (q 0x6D) (q 0x86) (q 0xCE) (bbXAdd cart k) (bbYAdd cart k)) := by
  have ex : bbXPos q 0 = q 0x86 := by unfold bbXPos; exact congrArg q (by decide)
  have ey : bbYPos q 0 = q 0xCE := by unfold bbYPos; exact congrArg q (by decide)
  have ep : bbPage q 0 = q 0x6D := by unfold bbPage; exact congrArg q (by decide)
  have e : cellOn (q 0x6D) (q 0x86) (q 0xCE) (bbXAdd cart k) (bbYAdd cart k) = bbAddr cart q 0 k &&& 0x7FF := by
    rw [← ex, ← ey, ← ep]; unfold cellOn; rfl
  rw [e]; rfl

theorem cell_empty (g x y dx dy : UInt8) (p : Between g x) (y1 : y ≤ 0xB4) (hx : dx ≤ 0x0D) (hy : dy ≤ 0x20) (lo : 0x20 ≤ y + dy) (up : y + dy < 0xD0) :
    empties (cellOn g x y dx dy) = true := by
  unfold empties cellOn; rcases p with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> bv_decide

/-- The cells his feet find in the floor. -/
theorem cell_floor (g x y dx : UInt8) (p : Between g x) (y1 : 0xB0 ≤ y) (y2 : y ≤ 0xB4) (hx : dx ≤ 0x0D) :
    ∃ c : UInt16, 190 ≤ c ∧ c ≤ 196 ∧ cellOn g x y dx 0x20 = floorCell c := by
  refine ⟨((g.toUInt16 <<< 8 ||| x.toUInt16) + dx.toUInt16) >>> 4, ?_⟩
  unfold cellOn floorCell; rcases p with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> bv_decide

/-- What the probes need of a state. -/
structure Clean (q : Ram) : Prop where
  empty : Empty q
  floor : Floor 190 196 q
  place : Between (q 0x6D) (q 0x86)
  low : q 0xCE ≤ 0xB4

theorem probe_rows (y dy : UInt8) (h : y ≤ 0xB4) (k : dy ≤ 0x18) : dy ≤ 0x20 ∧ y + dy < 0xD0 := by constructor <;> bv_decide
theorem foot_rows (y : UInt8) (h : y < 0xB0) : 0x20 ≤ y + 0x20 ∧ y + 0x20 < 0xD0 := by constructor <;> bv_decide

theorem Clean.none {q : Ram} (h : Clean q) {k dx dy : UInt8} (e : bbXAdd cart k = dx ∧ bbYAdd cart k = dy) (hx : dx ≤ 0x0D) (hy : dy ≤ 0x18) (lo : 0x20 ≤ q 0xCE + dy) :
    bbTile cart q 0 k = 0 := by
  have y := h.low
  rw [tile_on, e.1, e.2]
  exact h.empty _ (cell_empty _ _ _ _ _ h.place y hx (probe_rows _ _ y hy).1 lo (probe_rows _ _ y hy).2)

theorem Clean.foot {q : Ram} (h : Clean q) {k dx : UInt8} (e : bbXAdd cart k = dx ∧ bbYAdd cart k = 0x20) (hx : dx ≤ 0x0D) : Plain5 (bbTile cart q 0 k) := by
  have y := h.low
  rw [tile_on, e.1, e.2]
  rcases u8_split (q 0xCE) 0xB0 with c | c
  · exact .inl (h.empty _ (cell_empty _ _ _ _ _ h.place y hx (by decide) (foot_rows _ c).1 (foot_rows _ c).2))
  · obtain ⟨n, a, b, e⟩ := cell_floor _ (q 0x86) _ dx h.place c y hx
    rw [e, h.floor n a b]; exact .inr (.inr (.inr (.inl rfl)))

theorem empty_out (a : UInt16) (h : empties a = true) : bgcW.contains a = false ∧ (a == 0xEB) = false ∧ a ≠ 0x1D ∧ a ≠ 0x490 := by
  revert h; unfold empties; simp only [bgcW, List.contains_cons, List.contains_nil]; bv_decide
theorem floor_out (c : UInt16) : bgcW.contains (floorCell c) = false ∧ (floorCell c == 0xEB) = false ∧ floorCell c ≠ 0x1D ∧ floorCell c ≠ 0x490 := by
  unfold floorCell; simp only [bgcW, List.contains_cons, List.contains_nil]; bv_decide
theorem side_low (y : UInt8) : (8 ≤ y → y ≤ 0xB4 → 0x20 ≤ y + 0x18) ∧ (0x20 ≤ y → y ≤ 0xB4 → 0x20 ≤ y + 8 ∧ 0x20 ≤ y + 4) ∧ (0x10 ≤ y → y ≤ 0xB4 → 0x20 ≤ y + 0x12) := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide
theorem land_low (y : UInt8) (h : y ≤ 0xB4) : y &&& 0xF0 ≤ 0xB4 := by bv_decide

/-- The states his head and feet, and his sides, are checked in. -/
theorem OpenAt.states {r : Ram} (h : OpenAt r) : Clean (bgcPre r) ∧ (impeded cart (bgcPre r) (bgcY (bgcPre r)) = false → Clean (sideInput r)) := by
  have o {i : UInt16} (h1 : i ≠ 0x1D) (h2 : i ≠ 0x490) : bgcPre r i = r i := bgcPre_other r h1 h2
  have q6 := o (i := 0x6D) (by decide) (by decide)
  have q8 := o (i := 0x86) (by decide) (by decide)
  have qc := o (i := 0xCE) (by decide) (by decide)
  have a : Clean (bgcPre r) := ⟨fun a ha => by rw [o (empty_out a ha).2.2.1 (empty_out a ha).2.2.2]; exact h.empty a ha,
    fun c c0 c1 => by rw [o (floor_out c).2.2.1 (floor_out c).2.2.2]; exact h.floor c c0 c1, by rw [q6, q8]; exact h.place, by rw [qc]; exact h.low⟩
  refine ⟨a, fun imp => ?_⟩
  have fx := foot_place _ _ imp
  have k {i : UInt16} (w : bgcW.contains i = false) (n : (i == 0xEB) = false) : sideInput r i = bgcPre r i := by
    unfold sideInput bgcSideRam; rw [n, Bool.cond_false, footApply_other _ _ w]
  refine ⟨fun a' ha => (k (empty_out a' ha).1 (empty_out a' ha).2.1).trans (a.empty a' ha), fun c c0 c1 => (k (floor_out c).1 (floor_out c).2.1).trans (a.floor c c0 c1), ?_, ?_⟩
  · rw [show sideInput r 0x6D = bgcPre r 0x6D from (side_eq _ _ _ place_eb.1).trans (fx _ (.inl rfl)),
      show sideInput r 0x86 = bgcPre r 0x86 from (side_eq _ _ _ place_eb.2).trans (fx _ (.inr rfl))]
    exact a.place
  · rw [show sideInput r 0xCE = footApply (bgcPre r) (bgcY (bgcPre r)) 0xCE from sideRam_CE _ _, foot_CE]
    cases lands cart (bgcPre r) (bgcY (bgcPre r))
    · exact a.low
    · exact land_low _ a.low

/-- **Between the stairs and the pole the collision is covered**, and finds no wall that he could climb. -/
theorem OpenAt.covered {r : Ram} (h : OpenAt r) : bgcOk r = true ∧ collided r = bgcApply r := by
  obtain ⟨a, side⟩ := h.states
  have o {i : UInt16} (h1 : i ≠ 0x1D) (h2 : i ≠ 0x490) : bgcPre r i = r i := bgcPre_other r h1 h2
  have q7 := o (i := 0x754) (by decide) (by decide)
  have q1 := o (i := 0x714) (by decide) (by decide)
  have yb : bgcY (bgcPre r) = bif bgcPre r 0x714 != 0 || bgcPre r 0x754 != 0 then 2 else 0 := by
    unfold bgcY; rw [o (i := 0x704) (by decide) (by decide), h.dry]; rfl
  have box : bgcY (bgcPre r) = 0 ∨ bgcY (bgcPre r) = 2 := by
    rw [yb]; cases (bgcPre r 0x714 != 0 || bgcPre r 0x754 != 0) <;> simp
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 _ (box_mem box))
  have bs := box_small _ box
  have eb : sideInput r 0xEB = bbOffset cart (bgcY (bgcPre r)) := sideRam_EB _ _
  have dy : sideDy (bgcY (bgcPre r)) ≤ 0x18 ∧ (sideDy (bgcY (bgcPre r)) = 8 ∨ sideDy (bgcY (bgcPre r)) = 0x18) := by
    rcases box with e | e <;> rw [e] <;> decide
  have head (p : headProbed cart (bgcPre r) = true) : headTile cart (bgcPre r) (bgcY (bgcPre r)) = 0 := by
    have low := side_low (bgcPre r 0xCE)
    refine a.none ad.1 (by decide) (by rcases box with e | e <;> rw [e] <;> decide) ?_
    have p := of_decide_eq_true p
    obtain ⟨e0, e1⟩ := extent
    by_cases z : (bgcPre r 0x714 != 0 || bgcPre r 0x754 != 0) = true
    · have i := index_one _ _ (by rw [q7]; exact h.size) (by rw [q1, q7]; exact h.crouch) z
      rw [i, e1] at p
      have : bgcY (bgcPre r) = 2 := by rw [yb, z]; rfl
      rw [this]; exact low.2.2 p a.low
    · have z : (bgcPre r 0x714 != 0 || bgcPre r 0x754 != 0) = false := by simpa using z
      have i := index_zero _ _ z
      rw [i, e0] at p
      have : bgcY (bgcPre r) = 0 := by rw [yb, z]; rfl
      rw [this]; exact (low.2.1 p a.low).2
  have up (imp : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false) (u : 0x20 ≤ sideInput r 0xCE) :
      sideTile cart (sideInput r) 3 = 0 ∧ sideTile cart (sideInput r) 5 = 0 := by
    have c := side imp
    have low := side_low (sideInput r 0xCE)
    have hi : 0x20 ≤ sideInput r 0xCE + sideDy (bgcY (bgcPre r)) := by
      rcases dy.2 with e | e <;> rw [e]
      · exact (low.2.1 u c.low).1
      · exact low.1 (u8_20 u) c.low
    unfold sideTile; rw [eb]
    exact ⟨c.none ad.2.2.2.1 (by decide) dy.1 hi, c.none ad.2.2.2.2.2.1 (by decide) dy.1 hi⟩
  have lo (imp : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false) (l : 8 ≤ sideInput r 0xCE) :
      sideTile cart (sideInput r) 4 = 0 ∧ sideTile cart (sideInput r) 6 = 0 := by
    have c := side imp
    have hi := (side_low (sideInput r 0xCE)).1 l c.low
    unfold sideTile; rw [eb]
    exact ⟨c.none ad.2.2.2.2.1 (by decide) (by decide) hi, c.none ad.2.2.2.2.2.2 (by decide) (by decide) hi⟩
  have pole : onPole r = false := by
    cases imp : impeded cart (bgcPre r) (bgcY (bgcPre r))
    · have z : sideHitProbe cart (sideInput r) = 0 := by
        rcases u8_split (sideInput r 0xCE) 8 with t | t
        · exact probe_top t
        · have u3 : (decide (0x20 ≤ sideInput r 0xCE) && upperHit (sideTile cart (sideInput r) 3)) = false := by
            by_cases u : 0x20 ≤ sideInput r 0xCE
            · rw [(up imp u).1, show upperHit 0 = false by decide, Bool.and_false]
            · rw [decide_eq_false u]; rfl
          have u5 : (decide (0x20 ≤ sideInput r 0xCE) && upperHit (sideTile cart (sideInput r) 5)) = false := by
            by_cases u : 0x20 ≤ sideInput r 0xCE
            · rw [(up imp u).2, show upperHit 0 = false by decide, Bool.and_false]
            · rw [decide_eq_false u]; rfl
          have low := (side imp).low
          rw [probe_form t (y_low _ low), u3, u5, (lo imp t).1, (lo imp t).2]; rfl
      unfold onPole; rw [z]; simp
    · unfold onPole; rw [imp]; rfl
  have zero : Plain5 0 := .inl rfl
  refine ⟨ok_of (fun p => .inl (head p)) (a.foot ad.2.1 (by decide)) (a.foot ad.2.2.1 (by decide)) (fun imp u => ?_) (fun imp l => ?_), off_pole pole⟩
  · unfold upperProbes at u
    have k := up imp (of_decide_eq_true (Bool.and_eq_true_iff.1 u).1)
    rw [k.1, k.2]; exact ⟨zero, zero⟩
  · unfold lowerProbes at l
    have k := lo imp (of_decide_eq_true (Bool.and_eq_true_iff.1 l).1)
    rw [k.1, k.2]; exact ⟨⟨zero, by decide⟩, zero, by decide⟩

/-- **The ROM's run of the collision there**: `collided`, as by the pole. -/
theorem open_run (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7) (irq : (s.regs.p &&& 4 == 0) = false)
    (ok : s.bad = false) (h : OpenAt s.ram) : Back s ((CPU.runTo 0xB15D 1210).run s).2 := by
  obtain ⟨yes, same⟩ := h.covered
  obtain ⟨a, x, y, p, c, R, e, i, k⟩ := bgc_plain s code pc sp irq yes h.size
  rw [e]
  exact ⟨rfl, rfl, i, ok, rfl, fun j hj => by rw [same]; exact k j hj⟩

/-! ## What the frame needs before its collision -/

variable {r q r' : Ram}

/-- **At the collision he is at most 4 pixels in the floor**, with nothing asked of the collision: `OpenAt.low`, and `Soft4` by the pole. -/
theorem soft_ahead (s : Sink r q) (m : r 0xB5 = 1 → Moves r) (a : Falling.Airy r) (h : r 0xB5 = 1 → Grounded r) (one : q 0xB5 = 1) : Soft q := by
  by_cases o : r 0xB5 = 1
  · exact soft_of (m o) s.move one a (h o)
  · have k := s.enters o one
    have k : cat (q 0xCE) (q 0x416) < 0x600 := k
    unfold cat at k
    refine ⟨?_, fun j => ?_⟩
    · generalize q 0xCE = c at *; generalize q 0x416 = d at *; bv_decide
    · generalize q 0xCE = c at *; generalize q 0x416 = d at *; exfalso; bv_decide

/-- Above the floor's row `Grounded` needs no map: whatever the collision does, he keeps his height or goes up to a row. -/
theorem grounded_over (low : q 0xCE < 0xB0) (c : r' 0xCE = q 0xCE ∨ r' 0xCE = q 0xCE &&& 0xF0) : Grounded r' := by
  have k : r' 0xCE < 0xB0 := by
    generalize r' 0xCE = a at *; generalize q 0xCE = b at *
    rcases c with rfl | rfl
    · exact low
    · bv_decide
  have p : (airOf r').p < 0xB000 := by show cat _ _ < _; rw [(cat_lt (r' 0xCE) (r' 0x416)).2.1]; exact k
  exact ⟨fun _ => p, fun _ => by generalize (airOf r').p = p at *; bv_decide⟩

#print axioms open_run
#print axioms soft_ahead
#print axioms grounded_over
end Smb.Level.Surface.Soon
