import Smb.Level.Surface.PolePastTick
import Smb.Level.Surface.BriskHit
import Smb.Level.Surface.BriskWithin

/-!
# `Comes` in a RAM, through his movement and the collision

`Coming r`: `FrontOf.Comes` as it is carried between two frames, from pixel 3009.5 to 3162, for any size. It has one thing more, `foot`: where he may stand in the row of the pole's block.

* `Strides.fly`: behind the collision his height and speed are as his movement left them, and he is in the air: `Way`.
* `Strides.coming_hit`: any collision, where the map does not say what it is: left of pixel 3040, or higher up than `$97`, or in the floor.
* `Strides.coming_open`: a collision that does nothing (`open_run`).
* `Strides.coming_post`: the collision by the pole.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall Smb.Level.Surface.FrontOf
open Smb.Level.Surface.Falling (Collided Airy Strike Eases fall4)
open Smb.Exec.PoleBase (sv)
open Smb.Bound.Opening33 (X readX stopped)

variable {r r' s q e : Ram} {c c' d : Plan.Core} {n : Nat}

/-- **`Way`**, or he is in the air and will be on the floor or `Strong` left of pixel 3143.5: so of whoever comes from the left (`BriskEntry`). -/
def Towards (r : Ram) : Prop := Way (footOf r) ∨ r 0x1D ≠ 0 ∧ ∃ n : Nat, FrontOf.Within n (airOf r) ∧ placeR r + 640 * n < 804736

/-- **What a frame asks for** if it ends with the gravity of a jump: that of `Coming`, but if he stands before it his gravity may be anything. -/
structure Nears (r : Ram) : Prop where
  pull : (r 0x709, r 0x70A) ∈ pulls ∨ r 0x1D = 0
  way : r 0xB5 = 1 → placeR r < 809472 → Towards r
  /-- As in `Coming`. -/
  foot : r 0xB5 = 1 → placeR r < 809472 → r 0x1D = 0 → 0x9700 < (airOf r).p → (airOf r).p < 0xB000 → placeR r < 780416 ∨ 807936 ≤ placeR r

/-- **What is carried**: `Comes`, left of pixel 3162. -/
structure Coming (r : Ram) : Prop where
  pull : (r 0x709, r 0x70A) ∈ pulls
  way : r 0xB5 = 1 → placeR r < 809472 → Towards r
  /-- He stands in row `$A0` only left of pixel 3048.5, or on the pole's block. -/
  foot : r 0xB5 = 1 → placeR r < 809472 → r 0x1D = 0 → 0x9700 < (airOf r).p → (airOf r).p < 0xB000 → placeR r < 780416 ∨ 807936 ≤ placeR r

theorem Coming.nears (K : Coming r) : Nears r := ⟨.inl K.pull, K.way, K.foot⟩

theorem Coming.alike (K : Coming r) (h : Alike r r') : Coming r' := by
  have ft : footOf r' = footOf r := congrArg Spot.foot (spot_congr h.2)
  have a : airOf r' = airOf r := congrArg Foot.air ft
  have p : placeR r' = placeR r := congrArg Foot.p ft
  refine ⟨?_, ?_, ?_⟩
  · rw [h.2 0x709 (by decide), h.2 0x70A (by decide)]; exact K.pull
  · unfold Towards; rw [h.1, ft, p, a, h.2 0x1D (by decide)]; exact K.way
  · rw [h.1, a, p, h.2 0x1D (by decide)]; exact K.foot

/-- From pixel 3143.5 on it is `Comes` (`Comes.brisk_far` gives `Brisk` from there on). -/
theorem Coming.comes (K : Coming r) (one : r 0xB5 = 1) (lo : 804736 ≤ placeR r) (hi : placeR r < 809472) : FrontOf.Comes (footOf r) :=
  ⟨K.pull, (K.way one hi).resolve_right fun ⟨_, n, _, k⟩ => by omega⟩

/-- **`Brisk`, as `rover_past` asks for it.** -/
theorem Coming.brisk (K : Coming r) (V : Rove r) (a : Airy r) (lo : 807296 ≤ placeR r) (hi : placeR r < 809472) (one : r 0xB5 = 1) : Brisk (footOf r) :=
  (K.comes one (by omega) hi).brisk (V.inv one a (by omega)).2 lo

theorem Nears.brisk (K : Nears r) (V : Rove r) (a : Airy r) (lo : 807296 ≤ placeR r) (hi : placeR r < 809472) (one : r 0xB5 = 1) : Brisk (footOf r) := by
  by_cases z : r 0x1D = 0
  · exact ⟨fun _ k => absurd z k, fun _ k => absurd z k⟩
  · exact Coming.brisk ⟨K.pull.resolve_right z, K.way, K.foot⟩ V a lo hi one

/-- The standing part is `Airy`'s. -/
theorem coming_of (A : Airy e) (pull : (e 0x709, e 0x70A) ∈ pulls) (way : e 0xB5 = 1 → placeR e < 809472 → e 0x1D ≠ 0 → Towards e)
    (foot : e 0xB5 = 1 → placeR e < 809472 → e 0x1D = 0 → 0x9700 < (airOf e).p → (airOf e).p < 0xB000 → placeR e < 780416 ∨ 807936 ≤ placeR e) : Coming e :=
  ⟨pull, fun o hi => by
    by_cases z : e 0x1D = 0
    · exact .inl (.stands z (A.row z).2)
    · exact way o hi z, foot⟩

theorem cat_97 (y m : UInt8) : (y < 0x97 → cat y m ≤ 0x9700) ∧ (0xB0 ≤ y → 0xB000 ≤ cat y m) := by unfold cat; constructor <;> intro h <;> bv_decide
theorem cat_slow (v m : UInt8) (h : v = 0 ∨ v = 1 ∨ v = 0xFE) : cat v m < 0x200 ∨ 0xFE00 ≤ cat v m := by unfold cat; bv_decide
theorem cat_row (y m : UInt8) (h : cat y m &&& 0xF00 = 0) (a : 0xA000 ≤ cat y m) (b : cat y m < 0xB000) : y = 0xA0 := by unfold cat at *; bv_decide
theorem cat_nil (v m : UInt8) (h : cat v m = 0) : v = 0 := by unfold cat at h; bv_decide
theorem treads_way {c : Foot} {y : X} {m : Int} {b : AirS} (mv : Round.Treads c y m b) (s0 : c.st ≠ 0) : b ∈ airWays c.air := by
  cases mv with
  | ground _ z _ => exact absurd z s0
  | jump _ _ z _ _ _ => exact absurd z s0
  | flight _ _ _ _ _ _ _ way => exact way
theorem u8_five {y : UInt8} (h : y ≤ 5) : y < 0x97 := by bv_decide

section
variable (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (V : Rove r) (K : Coming r)
include x f m r8 K

/-- His movement keeps the gravities. -/
theorem Strides.pull : (c.p.ram 0x709, c.p.ram 0x70A) ∈ pulls := by
  have h := x.steered.same
  have a : airOf c.p.ram = airOf (moveRam s) := airOf_congr fun i hi => x.moved.agree i (by revert i; decide)
  have k : ((airOf s).g, (airOf s).d) ∈ pulls := by rw [h.airOf]; exact K.pull
  show ((airOf c.p.ram).g, (airOf c.p.ram).d) ∈ pulls
  rw [a]
  rcases Falling.air_goes (h.dry (mem_dry m).1) (by rw [h _ (by decide), r8]; decide) (f.falls h).state with ⟨_, _, w⟩ | ⟨_, _, w⟩ | ⟨_, _, w⟩
  · rw [w]; exact k
  · rw [w]; exact FrontOf.leap_pull _ _
  · exact way_pulls w k

include V
/-- **In the air behind the collision, as his movement left him.** `left`: if he slips off the block he is on its left. -/
theorem Strides.fly (hi : placeR r < 809472) (one : c.p.ram 0xB5 = 1) (air : airOf e = airOf c.p.ram) (st : e 0x1D ≠ 0) (deep : (airOf e).p < 0xB000)
    (slide : placeR e ≤ placeR r + 640) (speed : e 0x57 = c.p.ram 0x57 ∨ e 0x57 = 0)
    (left : r 0x1D = 0 → airOf c.p.ram = airOf r → 0xA000 ≤ (airOf r).p → placeR c.p.ram < 807936) : Towards e := by
  have h := x.steered.same
  by_cases o : s 0xB5 = 1
  · obtain ⟨y, hx, mv⟩ := presses_at (f.moves m r8 h o) x.moved.agree one
    have mv := mv.treads
    rw [h.foot] at mv
    have o' : r 0xB5 = 1 := (h _ (by decide)).symm.trans o
    have A := f.airy
    have G := f.grounded o'
    have v : c.p.ram 0x57 = y.v := congrArg X.v hx
    have sp : e 0x57 = y.v ∨ e 0x57 = 0 := by rw [← v]; exact speed
    have mv' : Round.Treads (footOf r) y (placeR c.p.ram) (footOf e).air := by show Round.Treads _ _ _ (airOf e); rw [air]; exact mv
    have old (w : Way (footOf r)) : Towards e := .inl ?_
    · rcases K.way o' hi with w | ⟨s0, n, w, near⟩
      · exact old w
      cases n with
      | zero => exact old (.strong s0 w)
      | succ n =>
        rcases w with w | w
        · exact old (.strong s0 w)
        have way : airOf e ∈ airWays (airOf r) := by
          rw [air]; exact treads_way mv s0
        exact .inr ⟨st, n, (w _ way).resolve_left fun k => u16_absurd deep k, by omega⟩
    refine flies (by show ((airOf e).g, (airOf e).d) ∈ pulls; rw [air]; exact x.pull f m r8 K) w V.sane mv' st (fun z => (A.row z).1) G.floor G.air deep slide sp fun s0 lo same => ?_
    have aq : airOf c.p.ram = airOf r := air.symm.trans same
    have deep' : (airOf r).p < 0xB000 := by rw [← aq, ← air]; exact deep
    rcases K.foot o' hi s0 lo deep' with k | k
    · exact .inl (by show placeR r < 781056; omega)
    · have l := left s0 aq (row_a (A.row s0).1 (fun z => u16_absurd lo z) deep').1
      have t := (treads_speed V.sane mv).1
      have t : placeR c.p.ram = placeR r + 16 * sv y.v := t
      right
      rcases sp with z | z
      · show sv (e 0x57) ≤ 0; rw [z]; omega
      · show sv (e 0x57) ≤ 0; rw [z]; decide
  · have ce := f.first m r8 h x.moved o one
    refine .inl (.strong st ?_)
    show Strong (airOf e)
    rw [air]
    exact .high (x.pull f m r8 K) ((cat_97 _ _).1 (u8_five ce))

/-! ## A collision that is not known -/

/-- **Left of pixel 3040, or higher up than `$97`, or in the floor.** -/
theorem Strides.coming_hit (lo : 770432 ≤ placeR r) (hi : placeR r < 809472) (one : c.p.ram 0xB5 = 1) (C : Collided c.p.ram e) (e8 : e 0x0E = 8) (S : Strike c.p.ram e)
    (at_ : placeR c.p.ram < 778240 ∨ c.p.ram 0xCE < 0x97 ∨ 0xB0 ≤ c.p.ram 0xCE) (A : Airy e) (R : Rove e) : Coming e := by
  have h := x.steered.same
  have mo := f.moved m h x.moved
  have es : placeR s = placeR r := congrArg Foot.p h.foot
  have B := Collided.beside C e8
  have D := Falling.Collided.drops C e8
  obtain ⟨a, b⟩ := aside_px B.2 (by omega) (by omega)
  have pu : Pushes c.p.ram e := by
    unfold Pushes
    rw [px_place, px_place, a]
    rcases b with b | b | ⟨b, v⟩
    · left; omega
    · left; omega
    · exact .inr ⟨v, by omega⟩
  have gain := f.gain m h x.moved pu
  have most := pu.most
  have pull : (e 0x709, e 0x70A) ∈ pulls := by rw [D.pull.1, D.pull.2]; exact x.pull f m r8 K
  rcases u8_split (c.p.ram 0xCE) 0xB0 with y | y
  · have at_ := at_.imp id fun k => k.resolve_right fun k => u8_absurd y k
    have high (k : c.p.ram 0xCE < 0x97) : (airOf e).p ≤ 0x9700 := (cat_97 _ _).1 (UInt8.lt_of_le_of_lt B.1.2.2 k)
    refine coming_of A pull (fun o hi' st => ?_) fun _ _ _ lo' _ => ?_
    · have deep := (R.grounded o).air st
      by_cases p : (airOf e).p ≤ 0x9700
      · exact .inl (.strong st (.high pull p))
      have far := at_.resolve_right fun k => p (high k)
      rcases Falling.Collided.eases C e8 with k | k
      · refine x.fly f m r8 V K hi one (airOf_congr fun i hi => ?_) st deep (by omega) (aside_speed B.2) fun _ _ _ => by omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
        · exact k _ (by decide)
        · exact k _ (by decide)
        · exact k _ (by decide)
        · exact k _ (by decide)
        · exact D.pull.1
        · exact D.pull.2
      · refine .inl (.soon 40 st (soon_low pull (UInt16.le_of_lt (UInt16.not_le.1 p)) deep (cat_slow _ _ k)) ?_)
        show placeR e + 640 * (40 : Nat) < 807296
        omega
    · rcases at_ with k | k
      · left; omega
      · exact (u16_absurd lo' (high k)).elim
  · have o : s 0xB5 = 1 := by
      refine Classical.byContradiction fun o => ?_
      have := f.first m r8 h x.moved o one
      exact u8_absurd (u8_five this) (UInt8.le_trans (by decide) y)
    have so := Soon.soft_of (f.moves m r8 h o) x.moved.agree one (f.air h) (f.ground h o)
    have t := (S.sunk ⟨x.eight.1, one, x.falls.state, y, UInt8.lt_of_le_of_lt so.1 (by decide), so.2 y⟩).resolve_right fun k => by rw [e8] at k; exact absurd k (by decide)
    refine coming_of A pull (fun _ _ st => absurd t.stands st) fun _ _ _ _ k => (u16_absurd k ((cat_97 _ _).2 ?_)).elim
    rw [t.height]; exact UInt8.le_refl _

/-! ## A collision that does nothing -/

/-- **Nothing is there.** -/
theorem Strides.coming_open (hi : placeR r < 809472) (one : c.p.ram 0xB5 = 1) (same : ∀ i ∈ pathCells, i ≠ 0x1D → i ≠ 0x490 → e i = c.p.ram i) (st : e 0x1D ≠ 0)
    (by_ : 807680 ≤ placeR c.p.ram → c.p.ram 0xCE < 0xA0) (A : Airy e) (R : Rove e) : Coming e := by
  have mo := f.moved m x.steered.same x.moved
  have p : placeR e = placeR c.p.ram := by
    unfold placeR; rw [same 0x6D (by decide) (by decide) (by decide), same 0x86 (by decide) (by decide) (by decide), same 0x400 (by decide) (by decide) (by decide)]
  have air : airOf e = airOf c.p.ram := airOf_congr fun i hi => same i (by revert i; decide) (by revert i; decide) (by revert i; decide)
  refine coming_of A ?_ (fun o _ _ => ?_) fun _ _ z => absurd z st
  · rw [same 0x709 (by decide) (by decide) (by decide), same 0x70A (by decide) (by decide) (by decide)]; exact x.pull f m r8 K
  · refine x.fly f m r8 V K hi one air st ((R.grounded o).air st) (by omega) (.inl (same 0x57 (by decide) (by decide) (by decide))) fun _ aq a0 => ?_
    refine Int.not_le.1 fun k => ?_
    have a0 : 0xA000 ≤ cat (c.p.ram 0xCE) (c.p.ram 0x416) := by show 0xA000 ≤ (airOf c.p.ram).p; rw [aq]; exact a0
    rw [(cat_ge _ _).1] at a0
    exact u8_absurd (by_ (by omega)) a0

/-! ## By the pole -/

/-- **The collision by the pole**, if he does not take hold of it. `Ahead` is what `rover_past` carries. -/
theorem Strides.coming_post (hi : placeR r < 809472) (p : AtPost c.p.ram) (off : ¬ Holds c.p.ram) (H : Ahead r)
    (at_ : c.p.ram 0xCE < 0x97 ∨ 808448 ≤ placeR c.p.ram ∨ 0xA0 ≤ c.p.ram 0xCE) (al : Alike (collided c.p.ram) e) (A : Airy e) (R : Rove e) : Coming e := by
  have h := x.steered.same
  obtain ⟨si, so⟩ := f.site m r8 h x.moved p
  have mo := f.moved m h x.moved
  have es : placeR s = placeR r := congrArg Foot.p h.foot
  have near := p.1.1
  have pu : Pushes c.p.ram e := (hit_place si so).same al.2
  have gain := f.gain m h x.moved pu
  have pe : placeR e = placeR (collided c.p.ram) := place_same al.2
  have pull : (e 0x709, e 0x70A) ∈ pulls := by
    rw [al.2 0x709 (by decide), al.2 0x70A (by decide), collided_other c.p.ram (by decide) (by decide) (by decide), collided_other c.p.ram (by decide) (by decide) (by decide)]
    exact x.pull f m r8 K
  have out (y1 : 0x97 ≤ c.p.ram 0xCE) (y2 : c.p.ram 0xCE < 0xA5) (a : 808448 ≤ placeR c.p.ram) (b : placeR c.p.ram < 809472) : False := by
    obtain ⟨x1, x2⟩ := px_window si a b
    exact off (holds_low si so x1 x2 y1 y2)
  have pg := si.page
  have f4 := (c.p.ram 0x400).toNat_lt
  have pq : placeR c.p.ram = (((c.p.ram 0x6D).toNat * 65536 + (c.p.ram 0x86).toNat * 256 + (c.p.ram 0x400).toNat : Nat) : Int) := rfl
  have pn : (c.p.ram 0x6D).toNat = 12 := by rw [pg]; rfl
  rcases near_of si so with a | a
  · obtain ⟨hd, sd, bx, b⟩ := a.behind
    have hd' : hd = 4 ∨ hd = 0x12 := bx.imp (·.1) (·.1)
    have at58 (k : placeR e < 809472) : c.p.ram 0x86 < 0x58 := by
      suffices placeR c.p.ram < 808960 by exact UInt8.lt_iff_toNat_lt.2 (by show _ < 88; omega)
      rcases u8_split (c.p.ram 0xCE) 0xA5 with y | y
      · have e1 := hit_rests si so y
        refine Int.not_le.1 fun z => out (UInt8.le_trans (by decide) a.y1) y (by omega) (by omega)
      · by_cases early : placeR r < 807296
        · omega
        have o : s 0xB5 = 1 := by
          refine Classical.byContradiction fun o => ?_
          exact u8_absurd (UInt8.lt_of_le_of_lt (f.first m r8 h x.moved o p.2) (by decide)) y
        have o' : r 0xB5 = 1 := (h _ (by decide)).symm.trans o
        obtain ⟨w, hx, mv⟩ := presses_at (f.moves m r8 h o) x.moved.agree p.2
        have mv := mv.treads
        rw [h.foot] at mv
        have inv := V.inv o' f.airy (by omega)
        exact ((H.low o').next inv.1 inv.2 (K.brisk V f.airy (by omega) hi o') hi mv (collides a hx (footOf r)).1 near (by
          show 0xA500 ≤ cat _ _; rw [(cat_ge _ _).2.1]; exact y)).2.1
    refine coming_of A pull (fun o hi' st => ?_) fun _ hi' z _ deep => ?_
    · have l : poleLands (c.p.ram 0x86) (c.p.ram 0xCE) (c.p.ram 0x9F) hd = false := by
        have := b.st
        rw [al.2 0x1D (by decide)] at st
        by_cases k : poleLands (c.p.ram 0x86) (c.p.ram 0xCE) (c.p.ram 0x9F) hd = true
        · rw [ite_eq_left k] at this; exact absurd this st
        · simpa using k
      have x8 := at58 hi'
      have vy := b.vy
      have fr := b.frac
      have yy := b.y
      rw [l, head_free a.x1 x8 a.y1 a.y2 hd'] at vy
      rw [l] at fr
      unfold poleY at yy; rw [l] at yy
      have air : airOf e = airOf c.p.ram := airOf_congr fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (al.2 _ (by decide)).trans yy
        · exact (al.2 _ (by decide)).trans (b.keep _ (by decide))
        · exact (al.2 _ (by decide)).trans vy
        · exact (al.2 _ (by decide)).trans fr
        · exact (al.2 _ (by decide)).trans (b.keep _ (by decide))
        · exact (al.2 _ (by decide)).trans (b.keep _ (by decide))
      have deep := (R.grounded o).air st
      refine x.fly f m r8 V K hi p.2 air st deep (by omega) (by rw [al.2 0x57 (by decide)]; exact hit_speed si so) fun s0 aq a0 => ?_
      refine Int.not_le.1 fun k => ?_
      have ww := (f.airy.row s0)
      rw [← aq] at ww a0
      have ya : c.p.ram 0xCE = 0xA0 := cat_row _ _ ww.1 a0 (by rw [air] at deep; exact deep)
      have va : c.p.ram 0x9F = 0 := cat_nil _ _ ww.2
      rw [ya, va, foot_there (UInt8.le_iff_toNat_le.2 (by show 84 ≤ _; omega)) x8 hd'] at l
      cases l
    · have l : poleLands (c.p.ram 0x86) (c.p.ram 0xCE) (c.p.ram 0x9F) hd = true := by
        have := b.st
        rw [al.2 0x1D (by decide)] at z
        by_cases k : poleLands (c.p.ram 0x86) (c.p.ram 0xCE) (c.p.ram 0x9F) hd = true
        · exact k
        · rw [ite_eq_right k] at this; exact absurd z this
      have yy := b.y
      unfold poleY at yy; rw [l] at yy
      have yb : c.p.ram 0xCE < 0xB0 := by
        have d : e 0xCE < 0xB0 := by rw [← (cat_lt (e 0xCE) (e 0x416)).2.1]; exact deep
        rw [al.2 0xCE (by decide), yy] at d
        revert d; show c.p.ram 0xCE &&& 0xF0 < 0xB0 → _
        generalize c.p.ram 0xCE = u; intro d; bv_decide
      obtain ⟨x5, y5⟩ := foot_here a.x1 a.y1 yb l
      have e1 := hit_rests si so y5
      have := UInt8.le_iff_toNat_le.1 x5
      rw [show (0x54 : UInt8).toNat = 84 from rfl] at this
      right; omega
  · have e1 : placeR e = placeR c.p.ram := by
      rw [pe]; exact hit_rests si so (UInt8.lt_trans a.y (by decide))
    have hig (k : placeR e < 809472) : (airOf e).p ≤ 0x9700 := by
      have y : c.p.ram 0xCE < 0x97 := by
        rcases u8_split (c.p.ram 0xCE) 0x97 with y | y
        · exact y
        rcases at_ with t | t | t
        · exact t
        · exact (out y (UInt8.lt_trans a.y (by decide)) t (by omega)).elim
        · exact (u8_absurd a.y t).elim
      refine (cat_97 _ _).1 ?_
      rw [al.2 0xCE (by decide), above_same a (by decide) (by decide) (by decide)]; exact y
    exact coming_of A pull (fun _ hi' st => .inl (.strong st (.high pull (hig hi')))) fun _ hi' _ lo' _ => (u16_absurd lo' (hig hi')).elim
end

#print axioms Strides.coming_hit
#print axioms Strides.coming_open
#print axioms Strides.coming_post
end Smb.Level.Surface.Steer
