import Smb.Level.Surface.EdgePast
import Smb.Level.Surface.BriskTick

/-!
# `Coming` through his movement and the collision, also at the screen's edges

The lemmas of `BriskComes` with `FitE` for `Fit8`.

* `flies_rim`: `flies` with the gain of `FitW.gain`.
* `Shoved r`: at 240 pixels from the screen's left edge, where only a wall's push takes him, he stands still. `shoved_step`: a frame of normal control leaves it. With it (`FitE.backward`) the edge does not
  carry him to the left with a speed to the right, and so not off the top of the pole's block (`Way.slips`).
* `edge_fly`, `edge_coming_hit`, `edge_coming_open`, `edge_coming_post`.
-/

/-! ## The numbers of 1-1

Places are in 1/256 pixel. -/

/-- Pixel 3009.5: the goombas are left of him. -/
local notation "begin_" => 770432
/-- Pixel 3040: the end of the stairs. -/
local notation "stairs" => 778240
/-- Pixel 3153.5: `Way.soon` is short of it. -/
local notation "beside_" => 807296
/-- Pixels 3155 and 3156: the top of the pole's block. -/
local notation "ledge" => 807680
local notation "block" => 807936
/-- Pixel 3158: the pole is in his reach. -/
local notation "touch" => 808448
/-- Pixel 3162: the middle of the pole. -/
local notation "mast" => 809472

namespace Smb.Level.Surface.FrontOf
open Smb.Level.Surface
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase Smb.Level.Play
open Smb.Bound.Opening33 (X stepX stopped)

/-- His routine does not ask where he is. -/
theorem treads_shift {c : Foot} {y : X} {m : Int} {b : AirS} (h : Round.Treads c y m b) (p : Int) : ∃ m', Round.Treads { c with p := p } y m' b := by
  cases h with
  | ground a s e => exact ⟨_, .ground a s e⟩
  | jump a l s n p e => exact ⟨_, .jump a l s n p e⟩
  | flight a l s n hi w e b => exact ⟨_, .flight a l s n hi w e b⟩

theorem way_shift {c : Foot} (h : Way c) (p : Int) (k : ∀ n : Nat, c.p + 640 * n < beside_ → p + 640 * n < beside_) : Way { c with p := p } := by
  cases h with
  | stands a b => exact .stands a b
  | strong a b => exact .strong a b
  | slips k a b => exact .slips k a ⟨b.few, b.path, b.speed⟩
  | waited a b => exact .waited a b
  | soon n a b e => exact .soon n a b (k n e)

/-- **`flies` where the screen's edge may take him along**: at most to the end of the second pixel from his own. -/
theorem flies_rim {c c' : Foot} {y : X} {m : Int} (pull : (c'.air.g, c'.air.d) ∈ pulls) (h : Way c) (ok : Round.Sane c.x) (mv : Round.Treads c y m c'.air) (st : c'.st ≠ 0)
    (row : c.st = 0 → c.air.p &&& 0xF00 = 0) (floor : c.st = 0 → c.air.p < 0xB100) (over : c.st ≠ 0 → c.air.p < 0xB000) (deep : c'.air.p < 0xB000)
    (slide : c'.p ≤ c.p + 640 ∨ c'.p < 256 * (c.p / 256 + 3)) (speed : c'.x.v = y.v ∨ c'.x.v = 0)
    (foot : c.st = 0 → 0x9700 < c.air.p → c'.air = c.air → c'.p < 781696 ∨ sv c'.x.v ≤ 0) : Way c' := by
  obtain ⟨m', mv'⟩ := treads_shift mv (c'.p - 640)
  exact flies (c := { c with p := c'.p - 640 }) pull (way_shift h _ fun n k => by omega) ok mv' st row floor over deep (by show c'.p ≤ c'.p - 640 + 640; omega) speed
    fun a b e => (foot a b e).imp_left fun k => by show c'.p - 640 < 781056; omega

#print axioms flies_rim
end Smb.Level.Surface.FrontOf

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall Smb.Level.Surface.FrontOf
open Smb.Level.Surface.Falling (Collided Airy Strike Eases fall4)
open Smb.Exec.PoleBase (sv)
open Smb.Bound.SpeedLink (hc speedOk)
open Smb.Bound.Opening33 (X readX stopped source)

variable {r r' s q e : Ram} {c c' d : Plan.Core} {n : Nat}

/-! ## At 240 pixels -/

/-- **At 240 pixels from the screen's left edge he stands still**: a wall has just pushed him there. -/
def Shoved (r : Ram) : Prop := Wide.dist r = 240 → r 0x57 = 0

/-- A frame of normal control leaves it. -/
theorem shoved_step {p : Nat} (hp : p ≤ 65000) (W : Wide.Whole p r) (h : SightMove r r') (z0 : r 0x70B = 0) (e8 : r 0x0E = 8) : Shoved r' := fun far => by
  have l := W.low; have u := W.high
  obtain ⟨_, _, d, R, _, _, _, _, _, _, k⟩ := Wide.frame_whole h.toSeeCore W.hale z0 e8 (UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega)) (by omega)
    (W.seen.read W.hale.firm.shown (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega))
  have := R.shown.2
  rcases k with k | k
  · omega
  · exact k.2.1

/-- So does one that leaves him where he is. -/
theorem Shoved.drift (S : Shoved r) (h : Play.Drift r r') : Shoved r' := fun far => by
  rcases h.speed with v | v
  · rw [v]; exact S ((Wide.dist_drift h).1.symm.trans far)
  · exact v
theorem Shoved.start (h : Wide.dist r < 240) : Shoved r := fun k => by omega

/-- **Held left of where he was, he has no speed to the right.** -/
theorem FitE.backward (f : FitE r) (m : late.Mem r) (st : Steered r s) (mv : Moved s q) (e8 : r 0x0E = 8) (far : 791040 ≤ placeR r) (S : Shoved r) (less : Push.px q < Push.px r) :
    q 0x57 = 0 ∨ 128 ≤ q 0x57 := by
  have h := st.same
  have d := Wide.dist_shown f.shown (UInt16.lt_trans f.world (by decide)) f.low
  have g := f.gap far
  have k : (Wide.gap r : Int) = Wide.dist r := d.2.2.1 (by omega)
  have sp : speedOk (s 0x57) = true := by rw [h _ (by decide)]; exact f.speed
  have eD : (hc s).D = (hc r).D := by rw [h.hc]; rfl
  obtain ⟨lock, hm⟩ := hc_move_pad (h.dry (mem_dry m).1).spring
  have w := right_back (hc s) (Stride.speed s) lock (source s 0x0C) (Stride.speed_ok sp) (by rw [h.edge]; exact f.edge) (by rw [h.left]; exact f.world)
    (by rw [eD]; exact ⟨UInt16.le_iff_toNat_le.2 (by show 4 ≤ Wide.gap r; omega), UInt16.le_iff_toNat_le.2 (by show Wide.gap r ≤ 240; omega)⟩)
  simp only at w
  rw [← hm] at w
  have ps : (hc s).P.toNat = Push.px r := by
    rw [show (hc s).P.toNat = Push.px s from px_at s]; unfold Push.px; rw [h 0x6D (by decide), h 0x86 (by decide)]
  have pq : (hc (moveRam s)).P.toNat = Push.px q := by
    rw [show (hc (moveRam s)).P.toNat = Push.px (moveRam s) from px_at _]; unfold Push.px; rw [mv.agree 0x6D (by decide), mv.agree 0x86 (by decide)]
  have v : (hc (moveRam s)).spd = q 0x57 := (mv.agree 0x57 (by decide)).symm
  rw [v] at w
  rcases w (UInt16.lt_iff_toNat_lt.2 (by omega)) with w | w | ⟨w1, w2, w3⟩
  · exact .inl w
  · exact .inr w
  · have r0 : r 0x57 = 0 := S (by rw [← k]; show ((hc r).D.toNat : Int) = 240; rw [← eD, w1]; rfl)
    rw [w3]
    obtain ⟨_, _, c0E, _⟩ := source_cells s ((h _ (by decide)).trans e8)
    exact left_slow (c0E.trans ((h _ (by decide)).trans e8)) ((h _ (by decide)).trans r0) w2

theorem rim_slide (g : placeR e ≤ placeR r + 640 ∨ Rimmed r e) : (footOf e).p ≤ (footOf r).p + 640 ∨ (footOf e).p < 256 * ((footOf r).p / 256 + 3) := by
  refine g.imp id fun g => ?_
  have g := g.2
  show placeR e < 256 * (placeR r / 256 + 3)
  rw [px_place, px_place]
  have := (e 0x400).toNat_lt; have := (r 0x400).toNat_lt; omega

section
variable (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (V : Rove r) (K : (c.p.ram 0x709, c.p.ram 0x70A) ∈ pulls → Nears r) (S240 : Shoved r)

include x f m r8 in
/-- **In the air he keeps the fall's gravity**: who has not jumped is not behind his movement what a jumper is. -/
theorem Strides.edge_old (a : r 0x1D ≠ 0) (o : r 0x70A = 0x28) : (c.p.ram 0x709, c.p.ram 0x70A) ∉ pulls := by
  have h := x.steered.same
  have e : airOf c.p.ram = airOf (moveRam s) := airOf_congr fun i hi => x.moved.agree i (by revert i; decide)
  have s1 : s 0x1D ≠ 0 := by rw [h _ (by decide)]; exact a
  have d : c.p.ram 0x70A = 0x28 := by
    show (airOf c.p.ram).d = _
    rw [e]
    rcases Falling.air_goes (h.dry (mem_dry m).1) (by rw [h _ (by decide), r8]; decide) (f.falls h).state with ⟨z, _, w⟩ | ⟨z, _, w⟩ | ⟨_, _, w⟩
    · exact absurd z s1
    · exact absurd z s1
    · rw [way_d w, h.airOf]; exact o
  intro k
  have := pulls_d k
  rw [d] at this; exact absurd this (by decide)

include x f m z r8 K V S240
omit z in
/-- **In the air behind the collision, as his movement left him.** `left`: if he slips off the block he is on its left. -/
theorem Strides.edge_fly (pc : (c.p.ram 0x709, c.p.ram 0x70A) ∈ pulls) (hi : placeR r < mast) (one : c.p.ram 0xB5 = 1) (air : airOf e = airOf c.p.ram) (st : e 0x1D ≠ 0) (deep : (airOf e).p < 0xB000)
    (slide : placeR e ≤ placeR r + 640 ∨ Rimmed r e) (speed : e 0x57 = c.p.ram 0x57 ∨ e 0x57 = 0)
    (left : r 0x1D = 0 → airOf c.p.ram = airOf r → 0xA000 ≤ (airOf r).p → placeR c.p.ram < block) : Towards e := by
  have K := K pc
  have h := x.steered.same
  by_cases o : s 0xB5 = 1
  · have mv := treads_raw (f.strolls m h r8 o) x.moved.agree one
    rw [h.foot] at mv
    have o' : r 0xB5 = 1 := (h _ (by decide)).symm.trans o
    have A := f.airy
    have G := f.grounded o'
    have sp : e 0x57 = Stride.speed s ∨ e 0x57 = 0 := by
      have v : c.p.ram 0x57 = moveRam s 0x57 := x.moved.agree _ (by decide)
      rcases speed with k | k
      · rw [k, v]; exact speed_move (h.dry (mem_dry m).1).spring
      · exact .inr k
    have mv' : Round.Treads (footOf r) (readX (Smb.Bound.Opening33.raw (source s))) (placeR s + 16 * sv (Stride.speed s)) (footOf e).air := by show Round.Treads _ _ _ (airOf e); rw [air]; exact mv
    have sl := rim_slide slide
    have old (w : Way (footOf r)) : Towards e := .inl ?_
    · rcases K.way o' hi with w | ⟨s0, n, w, near⟩
      · exact old w
      cases n with
      | zero => exact old (.strong s0 w)
      | succ n =>
        rcases w with w | w
        · exact old (.strong s0 w)
        have way : airOf e ∈ airWays (airOf r) := by rw [air]; exact treads_way mv s0
        refine .inr ⟨st, n, (w _ way).resolve_left fun k => u16_absurd deep k, ?_⟩
        have sl : placeR e ≤ placeR r + 640 ∨ placeR e < 256 * (placeR r / 256 + 3) := sl
        omega
    refine flies_rim (by show ((airOf e).g, (airOf e).d) ∈ pulls; rw [air]; exact pc) w V.sane mv' st (fun z => (A.row z).1) G.floor G.air deep sl sp fun s0 lo same => ?_
    have aq : airOf c.p.ram = airOf r := air.symm.trans same
    have deep' : (airOf r).p < 0xB000 := by rw [← aq, ← air]; exact deep
    rcases K.foot o' hi s0 lo deep' with k | k
    · refine .inl ?_
      show placeR e < 781696
      rcases slide with g | g
      · omega
      · have := g.most; omega
    · have l := left s0 aq (row_a (A.row s0).1 (fun z => u16_absurd lo z) deep').1
      have less : Push.px c.p.ram < Push.px r := by
        rw [px_place] at l k
        have := (r 0x400).toNat_lt; have := (c.p.ram 0x400).toNat_lt; omega
      have b := f.backward m x.steered x.moved r8 (by omega) S240 less
      right
      show sv (e 0x57) ≤ 0
      rcases speed with v | v
      · rw [v]; exact FrontOf.Back.sv b
      · rw [v]; decide
  · have ce := f.first m h r8 x.moved o one
    refine .inl (.strong st ?_)
    show Strong (airOf e)
    rw [air]
    exact .high pc ((cat_97 _ _).1 (u8_five ce))

/-! ## A collision that is not known -/

/-- **Left of pixel 3040, or higher up than `$97`, or in the floor.** -/
theorem Strides.edge_coming_hit (pull : (e 0x709, e 0x70A) ∈ pulls) (lo : begin_ ≤ placeR r) (hi : placeR r < mast) (one : c.p.ram 0xB5 = 1) (C : Collided c.p.ram e) (e8 : e 0x0E = 8) (S : Strike c.p.ram e)
    (at_ : placeR c.p.ram < stairs ∨ c.p.ram 0xCE < 0x97 ∨ 0xB0 ≤ c.p.ram 0xCE) (A : Airy e) (R : Rove e) : Coming e := by
  have mo := f.moved m z x.steered x.moved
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
  have gain := f.gain m z x.steered x.moved pu
  have most := pu.most
  have pc : (c.p.ram 0x709, c.p.ram 0x70A) ∈ pulls := by rw [← D.pull.1, ← D.pull.2]; exact pull
  rcases u8_split (c.p.ram 0xCE) 0xB0 with y | y
  · have at_ := at_.imp id fun k => k.resolve_right fun k => u8_absurd y k
    have high (k : c.p.ram 0xCE < 0x97) : (airOf e).p ≤ 0x9700 := (cat_97 _ _).1 (UInt8.lt_of_le_of_lt B.1.2.2 k)
    refine coming_of A pull (fun o hi' st => ?_) fun _ _ _ lo' _ => ?_
    · have deep := (R.grounded o).air st
      by_cases p : (airOf e).p ≤ 0x9700
      · exact .inl (.strong st (.high pull p))
      have far := at_.resolve_right fun k => p (high k)
      rcases Falling.Collided.eases C e8 with k | k
      · refine x.edge_fly f m r8 V K S240 pc hi one (airOf_congr fun i hi => ?_) st deep gain (aside_speed B.2) fun _ _ _ => by omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
        · exact k _ (by decide)
        · exact k _ (by decide)
        · exact k _ (by decide)
        · exact k _ (by decide)
        · exact D.pull.1
        · exact D.pull.2
      · refine .inl (.soon 40 st (soon_low pull (UInt16.le_of_lt (UInt16.not_le.1 p)) deep (cat_slow _ _ k)) ?_)
        show placeR e + 640 * (40 : Nat) < beside_
        omega
    · rcases at_ with k | k
      · left; omega
      · exact (u16_absurd lo' (high k)).elim
  · have so := f.soft m x.steered x.moved r8 one
    have t := (S.sunk ⟨x.eight.1, one, x.falls.state, y, UInt8.lt_of_le_of_lt so.1 (by decide), so.2 y⟩).resolve_right fun k => by rw [e8] at k; exact absurd k (by decide)
    refine coming_of A pull (fun _ _ st => absurd t.stands st) fun _ _ _ _ k => (u16_absurd k ((cat_97 _ _).2 ?_)).elim
    rw [t.height]; exact UInt8.le_refl _

/-! ## A collision that does nothing -/

/-- **Nothing is there.** -/
theorem Strides.edge_coming_open (pull : (e 0x709, e 0x70A) ∈ pulls) (hi : placeR r < mast) (one : c.p.ram 0xB5 = 1) (same : ∀ i ∈ pathCells, i ≠ 0x1D → i ≠ 0x490 → e i = c.p.ram i) (st : e 0x1D ≠ 0)
    (by_ : ledge ≤ placeR c.p.ram → c.p.ram 0xCE < 0xA0) (A : Airy e) (R : Rove e) : Coming e := by
  have mo := f.moved m z x.steered x.moved
  have p : placeR e = placeR c.p.ram := by
    unfold placeR; rw [same 0x6D (by decide) (by decide) (by decide), same 0x86 (by decide) (by decide) (by decide), same 0x400 (by decide) (by decide) (by decide)]
  have air : airOf e = airOf c.p.ram := airOf_congr fun i hi => same i (by revert i; decide) (by revert i; decide) (by revert i; decide)
  have pc : (c.p.ram 0x709, c.p.ram 0x70A) ∈ pulls := by
    rw [← same 0x709 (by decide) (by decide) (by decide), ← same 0x70A (by decide) (by decide) (by decide)]; exact pull
  refine coming_of A pull (fun o _ _ => ?_) fun _ _ z => absurd z st
  · refine x.edge_fly f m r8 V K S240 pc hi one air st ((R.grounded o).air st) (.inl (by omega)) (.inl (same 0x57 (by decide) (by decide) (by decide))) fun _ aq a0 => ?_
    refine Int.not_le.1 fun k => ?_
    have a0 : 0xA000 ≤ cat (c.p.ram 0xCE) (c.p.ram 0x416) := by show 0xA000 ≤ (airOf c.p.ram).p; rw [aq]; exact a0
    rw [(cat_ge _ _).1] at a0
    exact u8_absurd (by_ (by omega)) a0

/-! ## By the pole -/

/-- **The collision by the pole**, if he does not take hold of it. -/
theorem Strides.edge_coming_post (pull : (e 0x709, e 0x70A) ∈ pulls) (hi : placeR r < mast) (p : AtPost c.p.ram) (off : ¬ Holds c.p.ram) (H : Ahead r)
    (at_ : c.p.ram 0xCE < 0x97 ∨ touch ≤ placeR c.p.ram ∨ 0xA0 ≤ c.p.ram 0xCE) (al : Alike (collided c.p.ram) e) (A : Airy e) (R : Rove e) : Coming e := by
  obtain ⟨si, so⟩ := f.site m z x.steered x.moved r8 p
  have mo := f.moved m z x.steered x.moved
  have near := p.1.1
  have pu : Pushes c.p.ram e := (hit_place si so).same al.2
  have gain := f.gain m z x.steered x.moved pu
  have pe : placeR e = placeR (collided c.p.ram) := place_same al.2
  have pc : (c.p.ram 0x709, c.p.ram 0x70A) ∈ pulls := by
    rw [← collided_other c.p.ram (i := 0x709) (by decide) (by decide) (by decide), ← collided_other c.p.ram (i := 0x70A) (by decide) (by decide) (by decide), ← al.2 0x709 (by decide), ← al.2 0x70A (by decide)]
    exact pull
  have out (y1 : 0x97 ≤ c.p.ram 0xCE) (y2 : c.p.ram 0xCE < 0xA5) (a : touch ≤ placeR c.p.ram) (b : placeR c.p.ram < mast) : False := by
    obtain ⟨x1, x2⟩ := px_window si a b
    exact off (holds_low si so x1 x2 y1 y2)
  have pg := si.page
  have f4 := (c.p.ram 0x400).toNat_lt
  have pq : placeR c.p.ram = (((c.p.ram 0x6D).toNat * 65536 + (c.p.ram 0x86).toNat * 256 + (c.p.ram 0x400).toNat : Nat) : Int) := rfl
  have pn : (c.p.ram 0x6D).toNat = 12 := by rw [pg]; rfl
  rcases near_of si so with a | a
  · obtain ⟨hd, sd, bx, b⟩ := a.behind
    have hd' : hd = 4 ∨ hd = 0x12 := bx.imp (·.1) (·.1)
    have at58 (k : placeR e < mast) : c.p.ram 0x86 < 0x58 := by
      suffices placeR c.p.ram < 808960 by exact UInt8.lt_iff_toNat_lt.2 (by show _ < 88; omega)
      rcases u8_split (c.p.ram 0xCE) 0xA5 with y | y
      · have e1 := hit_rests si so y
        refine Int.not_le.1 fun z => out (UInt8.le_trans (by decide) a.y1) y (by omega) (by omega)
      · by_cases early : placeR r < beside_
        · omega
        have o : s 0xB5 = 1 := by
          refine Classical.byContradiction fun o => ?_
          exact u8_absurd (UInt8.lt_of_le_of_lt (f.first m x.steered.same r8 x.moved o p.2) (by decide)) y
        obtain ⟨o', inv, w, _, tk, ld, _⟩ := x.edge_step f m z r8 V hi p o
        exact ((H.low o').takes inv.1 inv.2 ((K pc).brisk V f.airy (by omega) hi o') hi tk ld near (by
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
      refine x.edge_fly f m r8 V K S240 pc hi p.2 air st deep gain (by rw [al.2 0x57 (by decide)]; exact hit_speed si so) fun s0 aq a0 => ?_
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
  · have hig (k : placeR e < mast) : (airOf e).p ≤ 0x9700 := by
      have e1 : placeR e = placeR c.p.ram := by
        rw [pe]; exact hit_rests si so (UInt8.lt_trans a.y (by decide))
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

#print axioms shoved_step
#print axioms FitE.backward
#print axioms Strides.edge_coming_hit
#print axioms Strides.edge_coming_open
#print axioms Strides.edge_coming_post
end Smb.Level.Surface.Steer
