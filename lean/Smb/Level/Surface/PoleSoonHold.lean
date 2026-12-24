import Smb.Level.Surface.CastleWall
import Smb.Level.Surface.PoleHold
import Smb.Level.Surface.PoleSoonLow

/-!
# `PoleSoonLow` about the ROM's collision

`goes`: a collision on a path is a step of `Goes`: besides `Walks`, above `$A5` it leaves his place alone, and lower down it leaves the direction of the wall in
`$490`. `Holds.reach`, `Holds.lowHold`: where the ROM lets him take hold, the pole is in reach, and at a height of `$A2` or more it is a `LowHold`.
`hold_8`, `hold_9`, `hold_2`: the bounds of `PoleSoonLow` for `Holds`.
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Play Smb.Level.Surface
open Smb.Exec.PoleSoon (mark inReach)
open Smb.Bound.Opening33 (X stopped readX)
set_option maxRecDepth 12000

/-! ## `$490` and the place, on bytes -/

def hit8 (x y vy md hd sd : UInt8) : UInt8 :=
  bif poleStops x y vy hd then (bif md == 1 then 2 else 1) else bif poleSide x (poleY x y vy hd) sd == 0 then 3 else bif poleSide x (poleY x y vy hd) sd == 1 then 2 else 1
def mark8 (x : UInt8) (low feet up right : Bool) : UInt8 :=
  bif feet && !(up && !(0x58 ≤ x && x ≤ 0x67)) && 0x54 ≤ x && x ≤ 0x6C then (bif right then 2 else 1)
  else bif low && 0x5E ≤ x && x ≤ 0x6D then 1 else bif low && 0x53 ≤ x && x ≤ 0x62 then 2 else 3

theorem hit_mark {x y vy md hd sd : UInt8} (x1 : 0x40 ≤ x) (x2 : x < 0x80) (y1 : 0xA5 ≤ y) (y2 : y ≤ 0xB4) (box : (hd = 4 ∧ sd = 8) ∨ (hd = 0x12 ∧ sd = 0x18))
    (dn : 0xB0 ≤ y → vy < 0x80) : hit8 x y vy md hd sd = mark8 x (decide (0xA8 ≤ y)) (decide (y < 0xB0)) (decide (0x80 ≤ vy)) (md == 1) := by
  unfold hit8 mark8 poleSide poleY poleStops poleLands poleSolid poleHead poleBump poleFoot tileAt poleMap cellAt upperHit climbable climbExt
  simp only [bne] at *
  bv_decide

/-- At `$A0` to `$A4` nothing pushes him: his sides find the pole or nothing. -/
theorem no_push {x y v vy md hd sd : UInt8} (x1 : 0x40 ≤ x) (x2 : x < 0x80) (y1 : 0xA0 ≤ y) (y2 : y ≤ 0xA4) (box : (hd = 4 ∧ sd = 8) ∨ (hd = 0x12 ∧ sd = 0x18)) :
    poleX x y v vy md hd sd = x := by
  unfold poleX polePush poleWall poleSide poleY poleStops poleLands poleSolid poleHead poleBump poleFoot tileAt poleMap cellAt upperHit climbable climbExt
  simp only [bne] at *
  bv_decide

theorem mark_bytes : ((List.range 64).all fun n => Exec.PoleBase.bools.all fun l => Exec.PoleBase.bools.all fun f => Exec.PoleBase.bools.all fun u =>
    Exec.PoleBase.bools.all fun r => mark ((3136 + n : Nat) : Int) l f u r == (mark8 (0x40 + n.toUInt8) l f u r).toNat) = true := by native_decide

theorem mark_at {x : UInt8} (x1 : 0x40 ≤ x) (x2 : x < 0x80) (l f u r : Bool) : mark (3072 + x.toNat) l f u r = (mark8 x l f u r).toNat := by
  have n1 : 64 ≤ x.toNat := UInt8.le_iff_toNat_le.1 x1
  have n2 : x.toNat < 128 := UInt8.lt_iff_toNat_lt.1 x2
  have B : ∀ b : Bool, b ∈ Exec.PoleBase.bools := by decide
  have t := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 mark_bytes (x.toNat - 64)
    (List.mem_range.2 (by omega))) l (B l)) f (B f)) u (B u)) r (B r)
  have e : ((3136 + (x.toNat - 64) : Nat) : Int) = 3072 + x.toNat := by omega
  have ex : 0x40 + (x.toNat - 64).toUInt8 = x := by
    have : (x.toNat - 64).toUInt8 = x - 0x40 := by
      apply UInt8.toNat.inj
      rw [UInt8.toNat_sub_of_le _ _ x1]
      show (x.toNat - 64) % 256 = x.toNat - 64
      omega
    rw [this]; bv_decide
  rw [e, ex] at t
  exact eq_of_beq t

/-! ## `$490` behind the collision -/

theorem and_wall (w : UInt8) : (0xFF &&& (bif w == 1 then 0xFE else 0xFD) : UInt8) &&& 3 = bif w == 1 then 2 else 1 := by cases w == 1 <;> decide

theorem hit_is {r : Ram} (h : Ready r) : ∃ hd sd : UInt8, ((hd = 4 ∧ sd = 8) ∨ (hd = 0x12 ∧ sd = 0x18)) ∧
    collided r 0x490 &&& 3 = hit8 (r 0x86) (r 0xCE) (r 0x9F) (r 0x45) hd sd := by
  obtain ⟨ft, st⟩ := h.states
  have en : bgcEnter r = true := by unfold bgcEnter; rw [h.live, h.engine]; decide
  have go : bgcGo r = true := by unfold bgcGo; rw [en, h.screen, decide_eq_true (y_low _ h.y2)]; rfl
  have o : ∀ {i : UInt16}, i ≠ 0x1D → i ≠ 0x490 → bgcPre r i = r i := fun h1 h2 => bgcPre_other r h1 h2
  have f4 := foot_490 (bgcPre r) (bgcY (bgcPre r)) (pre_490 go)
  rw [o (i := 0x45) (by decide) (by decide)] at f4
  have L := ft.lands
  have I := ft.stops
  rw [o (i := 0x86) (by decide) (by decide), o (i := 0xCE) (by decide) (by decide), o (i := 0x9F) (by decide) (by decide)] at L I
  have sce : sideInput r 0xCE = poleY (r 0x86) (r 0xCE) (r 0x9F) (headDy (bgcY (bgcPre r))) := by
    refine (sideRam_CE _ _).trans ?_
    rw [foot_CE, L, o (i := 0xCE) (by decide) (by decide)]; rfl
  have ssp : sideInput r 0x70E = 0 := by
    refine (side_eq _ _ _ (by decide)).trans ?_
    rw [footApply_other _ _ (by decide)]; exact (o (by decide) (by decide)).trans h.spring
  have box := ft.box
  refine ⟨headDy (bgcY (bgcPre r)), sideDy (bgcY (bgcPre r)), (box_small _ box).2.2.2, ?_⟩
  rw [collided_eq go ssp (fun imp z => by
    obtain ⟨sb, a, b, y1, y2, eb⟩ := st imp
    exact side_tile sb a (by rw [b]; exact h.x1) (by rw [b]; exact h.x2) y1 y2 eb box z) (by decide)]
  unfold hit8
  rw [← I]
  cases imp : impeded cart (bgcPre r) (bgcY (bgcPre r)) <;> rw [imp] at f4
  · obtain ⟨sb, a, b, y1, y2, eb⟩ := st imp
    have f : footApply (bgcPre r) (bgcY (bgcPre r)) 0x490 = 0xFF := f4
    have wl := side_wall sb a b h.x1 h.x2 sce (by rw [← sce]; exact y1) (by rw [← sce]; exact y2) eb box
    rw [← wl]
    by_cases w : wallOf (sideInput r) = 0
    · simp only [w, f, Bool.false_eq_true, ite_false, ite_true, BEq.rfl, Bool.cond_false, Bool.cond_true]; decide
    · have nz : (wallOf (sideInput r) == 0) = false := by simpa using w
      have i4 : impedeRam (wallOf (sideInput r)) (footApply (bgcPre r) (bgcY (bgcPre r))) 0x490 =
          0xFF &&& (bif wallOf (sideInput r) == 1 then 0xFE else 0xFD) := by rw [impede_490, f]
      simp only [w, nz, Bool.false_eq_true, ite_false, Bool.cond_false, i4]
      exact and_wall _
  · have i4 : footApply (bgcPre r) (bgcY (bgcPre r)) 0x490 = 0xFF &&& (bif r 0x45 == 1 then 0xFE else 0xFD) := f4
    simp only [ite_true, Bool.cond_true, i4]
    exact and_wall _

/-- His place, on page `$0C`. -/
theorem place_c {r : Ram} (page : r 0x6D = 0x0C) : placeR r = ((3072 + (r 0x86).toNat) * 256 + (r 0x400).toNat : Int) := by
  unfold placeR; rw [page]; rw [show (0x0C : UInt8).toNat = 12 from rfl]; omega

/-- **A collision of the ROM on a path is a step of `Goes`.** -/
theorem goes {s : Spot} {r : Ram} {y : X} (inv : Round.Inv s.foot ∧ Level s.foot) (t : Site r) (hx : readX r = stopped y y.v)
    (mv : Presses s.foot s.hit y (placeR r) (airOf r)) : Goes s ⟨footOf (collided r), collided r 0x490⟩ := by
  rcases Site.near inv t mv.treads with h | h
  · obtain ⟨a, b, d⟩ := collides h hx s.foot
    refine .step mv a b d (fun low => ?_) fun low _ _ => ?_
    · have low : r 0xCE < 0xA5 := by rw [← (cat_lt (r 0xCE) (r 0x416)).1]; exact low
      obtain ⟨hd, sd, box, B⟩ := h.behind
      have k4 : collided r 0x400 = r 0x400 := B.keep _ (by decide)
      show placeR (collided r) = placeR r
      rw [place_c h.page, place_c B.page, k4, B.x, no_push h.x1 h.x2 h.y1 (under_a5 low) box]
    · have low : 0xA5 ≤ r 0xCE := by rw [← (cat_ge (r 0xCE) (r 0x416)).2.1]; exact low
      obtain ⟨hd, sd, box, e⟩ := hit_is h
      have er : rightOf y = (r 0x45 == 1) := by
        have a : r 0x45 = (stopped y y.v).md := congrArg X.md hx
        rw [a]; exact (stopped_md y y.v).1.symm
      obtain ⟨_, _, g8, _, _⟩ := cat_ge (r 0xCE) (r 0x416)
      have d1 : decide (0xA800 ≤ (airOf r).p) = decide (0xA8 ≤ r 0xCE) := by show decide (0xA800 ≤ cat _ _) = _; simp only [g8]
      have d2 : decide ((airOf r).p < 0xB000) = decide (r 0xCE < 0xB0) := by show decide (cat _ _ < 0xB000) = _; simp only [(cat_lt (r 0xCE) (r 0x416)).2.1]
      have d3 : decide (0x8000 ≤ (airOf r).w) = decide (0x80 ≤ r 0x9F) := by show decide (0x8000 ≤ cat _ _) = _; simp only [(cat_ge (r 0x9F) (r 0x433)).2.2.2.2]
      have f := (r 0x400).toNat_lt
      have em : placeR r / 256 = 3072 + (r 0x86).toNat := by rw [place_c h.page]; omega
      show (collided r 0x490 &&& 3).toNat = _
      rw [e, hit_mark h.x1 h.x2 low h.y2 box h.dn, em, d1, d2, d3, er, mark_at h.x1 h.x2]
  · obtain ⟨a, b, d⟩ := collides_above h hx s.foot
    refine .step mv a b d (fun _ => ?_) fun low => ?_
    · obtain ⟨_, _, a⟩ := h.air
      have k {i : UInt16} (n : i ≠ 0x9F) (n1 : i ≠ 0x1D) (n4 : i ≠ 0x490) : collided r i = r i :=
        (h.behind n4).trans ((a.keeps n).trans (bgcPre_other r n1 n4))
      show placeR (collided r) = placeR r
      unfold placeR
      rw [k (by decide) (by decide) (by decide), k (by decide) (by decide) (by decide), k (by decide) (by decide) (by decide)]
    · exact (u16_absurd (below_a5 (cat_above _ _ h.y)) low).elim

/-! ## The grab -/

theorem reach_x (x dx : UInt8) (x1 : 0x40 ≤ x) (x2 : x < 0x80) (hd : dx = 2 ∨ dx = 0x0D) (w : 6 ≤ x &&& 15 ∧ x &&& 15 ≤ 9)
    (c : (((((0x0C : UInt8) + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4 ||| ((dx + x) >>> 4)) &&& 0x0F) +
      (bif ((((0x0C : UInt8) + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4 ||| ((dx + x) >>> 4)) >>> 4 == 0 then 0x00 else 0xD0) = 6) :
    (0x56 ≤ x ∧ x ≤ 0x59) ∨ (0x66 ≤ x ∧ x ≤ 0x69) := by bv_decide

/-- **Where he takes hold the pole is in reach**: pixels 3158 to 3161 and 3174 to 3177. -/
theorem _root_.Smb.Level.Surface.Holds.reach {r : Ram} (h : Holds r) (at_ : Ready r ∨ (Above r ∧ Straight r)) :
    ((0x56 ≤ r 0x86 ∧ r 0x86 ≤ 0x59) ∨ (0x66 ≤ r 0x86 ∧ r 0x86 ≤ 0x69)) ∧ inReach (placeR r / 256) = true := by
  have at' : Ready r ∨ Above r := at_.imp id (·.1)
  have c := h.column at_
  obtain ⟨_, k, _⟩ := h.probe at'
  have pg : r 0x6D = 0x0C := at'.elim (·.page) (·.page)
  have x1 : 0x40 ≤ r 0x86 := at'.elim (·.x1) (·.x1)
  have x2 : r 0x86 < 0x80 := at'.elim (·.x2) (·.x2)
  obtain ⟨s8, s6⟩ := side_x (on_imp h.1)
  have box : bgcY (bgcPre r) = 0 ∨ bgcY (bgcPre r) = 2 := at'.elim (·.states.1.box) (·.air.2.2.box2)
  have eb : sideInput r 0xEB = bbOffset cart (bgcY (bgcPre r)) := sideRam_EB _ _
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 _ (box_mem box))
  have w := h.2
  unfold window at w
  have w := window_le w
  rw [s8] at w
  have dd : bbXAdd cart (sideInput r 0xEB + sideHitProbe cart (sideInput r)) = 2 ∨ bbXAdd cart (sideInput r 0xEB + sideHitProbe cart (sideInput r)) = 0x0D := by
    rw [eb]
    rcases k with e | e <;> rw [e]
    · exact .inl ad.2.2.2.2.1.1
    · exact .inr ad.2.2.2.2.2.2.1
  have x : (0x56 ≤ r 0x86 ∧ r 0x86 ≤ 0x59) ∨ (0x66 ≤ r 0x86 ∧ r 0x86 ≤ 0x69) := by
    refine reach_x _ _ x1 x2 dd w ?_
    change bbLo cart (sideInput r) 0 (sideInput r 0xEB + sideHitProbe cart (sideInput r)) = 6 at c
    have ex : bbXPos (sideInput r) 0 = r 0x86 := by unfold bbXPos; exact (congrArg (sideInput r) (by decide)).trans s8
    have ep : bbPage (sideInput r) 0 = 0x0C := by unfold bbPage; exact (congrArg (sideInput r) (by decide)).trans (s6.trans pg)
    unfold bbLo bbColumn bbXSum at c
    simp only [ex, ep] at c
    exact c
  refine ⟨x, ?_⟩
  have f := (r 0x400).toNat_lt
  have em : placeR r / 256 = 3072 + (r 0x86).toNat := by rw [place_c pg]; omega
  rw [em]; unfold inReach
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases x with ⟨a, b⟩ | ⟨a, b⟩
  · have a : 86 ≤ (r 0x86).toNat := UInt8.le_iff_toNat_le.1 a
    have b : (r 0x86).toNat ≤ 89 := UInt8.le_iff_toNat_le.1 b
    left; omega
  · have a : 102 ≤ (r 0x86).toNat := UInt8.le_iff_toNat_le.1 a
    have b : (r 0x86).toNat ≤ 105 := UInt8.le_iff_toNat_le.1 b
    right; omega

/-- At `$A2` to `$A4`, a foot over the block, he is not stopped only while he rises. -/
theorem low_up {x y vy hd : UInt8} (x1 : (0x56 ≤ x ∧ x ≤ 0x59) ∨ (0x66 ≤ x ∧ x ≤ 0x69)) (y1 : 0xA0 ≤ y) (y2 : y ≤ 0xB4) (h : hd = 4 ∨ hd = 0x12)
    (l : 0xA2 ≤ poleY x y vy hd) (t : poleY x y vy hd ≤ 0xA4) : 0x80 ≤ vy ∧ 0xA2 ≤ y ∧ y < 0xA5 := by
  unfold poleY poleLands poleSolid poleHead poleBump poleFoot tileAt poleMap cellAt at *
  simp only [bne] at *
  bv_decide

/-- **A grab at `$A2` or lower down is a `LowHold`.** -/
theorem _root_.Smb.Level.Surface.Holds.lowHold {r : Ram} (h : Holds r) (at_ : Ready r ∨ Above r) (l : 0xA2 ≤ sideInput r 0xCE) (top : sideInput r 0xCE ≤ 0xA4) :
    LowHold (placeR r) (airOf r) := by
  rcases at_ with a | a
  · obtain ⟨x, i⟩ := h.reach (.inl a)
    obtain ⟨ft, _⟩ := a.states
    have o : ∀ {i : UInt16}, i ≠ 0x1D → i ≠ 0x490 → bgcPre r i = r i := fun h1 h2 => bgcPre_other r h1 h2
    have L := ft.lands
    rw [o (i := 0x86) (by decide) (by decide), o (i := 0xCE) (by decide) (by decide), o (i := 0x9F) (by decide) (by decide)] at L
    have sce : sideInput r 0xCE = poleY (r 0x86) (r 0xCE) (r 0x9F) (headDy (bgcY (bgcPre r))) := by
      refine (sideRam_CE _ _).trans ?_
      rw [foot_CE, L, o (i := 0xCE) (by decide) (by decide)]; rfl
    rw [sce] at l top
    obtain ⟨u, y1, y2⟩ := low_up x a.y1 a.y2 (box_small _ ft.box).2.2.1 l top
    refine ⟨⟨?_, ?_⟩, ?_, i⟩
    · show 0xA200 ≤ cat _ _; unfold cat; bv_decide
    · show cat _ _ < 0xA500; rw [(cat_lt _ _).1]; exact y2
    · show 0x8000 ≤ cat _ _; rw [(cat_ge _ _).2.2.2.2]; exact u
  · exact (u8_absurd (by have := a.beside.y; bv_decide : sideInput r 0xCE < 0xA2) l).elim

/-! ## The bounds, for `Holds` -/

/-- What is asked of the state the count starts at: the invariants of the paths by the pole, and `Quick`. -/
structure From (c : Foot) : Prop where
  inv : Round.Inv c ∧ Level c
  quick : Quick c

theorem From.placed {c : Foot} (h : From c) : Placed c :=
  ⟨h.inv.1.1, h.inv.2, h.quick, h.inv.1.2.elim (fun k => ⟨none, k⟩) fun ⟨t, is, _⟩ => ⟨some t, is⟩⟩

theorem inv_path {w : Nat → Spot} (h : Round.Inv (w 0).foot ∧ Level (w 0).foot) {n : Nat} (path : ∀ i, i < n → Goes (w i) (w (i + 1))) :
    Round.Inv (w n).foot ∧ Level (w n).foot := by
  induction n with
  | zero => exact h
  | succ n ih => exact Round.next (ih fun i hi => path i (by omega)) (path n (by omega)).walks

variable {w : Nat → Spot} {n : Nat} {r : Ram} {y : X}

theorem hold_low (start : From (w 0).foot) (path : ∀ i, i < n → Goes (w i) (w (i + 1))) (t : Site r)
    (mv : Presses (w n).foot (w n).hit y (placeR r) (airOf r)) (h : Holds r) (low : 0xA2 ≤ sideInput r 0xCE) : LowHold (placeR r) (airOf r) :=
  have inv := inv_path start.inv path
  h.lowHold (Site.near inv t mv.treads) low (h.high inv t mv.treads)

/-- **From below pixel 3155.5 the ROM lets him take hold at a height of `$A2` or more in frame 8 at the earliest.** `r` is the state at the collision of frame `n + 1`. -/
theorem hold_8 (start : From (w 0).foot) (place : (w 0).foot.p < 807808) (path : ∀ i, i < n → Goes (w i) (w (i + 1))) (t : Site r)
    (mv : Presses (w n).foot (w n).hit y (placeR r) (airOf r)) (h : Holds r) (low : 0xA2 ≤ sideInput r 0xCE) : 7 ≤ n :=
  low_grab_8 start.placed place path mv (hold_low start path t mv h low)

/-- **From below pixel 3153 in frame 9 at the earliest.** -/
theorem hold_9 (start : From (w 0).foot) (place : (w 0).foot.p < 807168) (path : ∀ i, i < n → Goes (w i) (w (i + 1))) (t : Site r)
    (mv : Presses (w n).foot (w n).hit y (placeR r) (airOf r)) (h : Holds r) (low : 0xA2 ≤ sideInput r 0xCE) : 8 ≤ n :=
  low_grab_9 start.placed place path mv (hold_low start path t mv h low)

/-- **At any height, from below pixel 3155.5, not in the first frame.** -/
theorem hold_2 (start : From (w 0).foot) (place : (w 0).foot.p < 807808) (path : ∀ i, i < n → Goes (w i) (w (i + 1))) (t : Site r) (st : Straight r)
    (mv : Presses (w n).foot (w n).hit y (placeR r) (airOf r)) (h : Holds r) : 1 ≤ n :=
  any_grab_2 start.placed place path mv (h.reach ((Site.near (inv_path start.inv path) t mv.treads).imp id fun a => ⟨a, st⟩)).2

#print axioms goes
#print axioms hold_8
#print axioms hold_9
#print axioms hold_2
end Smb.Level.Surface.Soon
