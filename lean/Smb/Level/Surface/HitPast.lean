import Smb.Level.Surface.HitBlow
import Smb.Level.Surface.SwiftTick
import Smb.Level.Surface.HurtAt
import Smb.Level.Surface.PulledTick
import Smb.Level.Surface.PerchTick

/-!
# What is known of him when he is hurt

`Blow.past`: behind a frame that hurts him there is a state `t` in normal control at the enemies, `Injured t r'`, with all that is carried of his heights (`Struck`): `Rove`, `Aloft`, `Arc`, `Pulled`, `Swift`, `Low`; and
`Blow.edged`: over the stairs only a wall takes him left of the screen's edge.

`t` is the state at the enemies, or, where nothing can hold him up (`Lofty`), the end of the frame itself, as `$1D` = 1 there.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Surface.Falling (Collided Aloft Airy)
open Smb.Level.Play.Hurt (Injured)
open Smb.Level.Surface.Arcs (Arc Went Bends Skips Lofty floatL collided_bends aside_by1 rises_wide way_wide settle drop fast drop_same fast_same fast_up)
open Smb.Level.Surface.Skies (High)
open Smb.Level.Surface.Perched (Swift Low)

/-! ## The level's numbers, in 256ths of a pixel -/

/-- Pixel 3009.5, as in `HitBlow`. -/
local notation "poleFrom" => (770432 : Int)
/-- Pixel 3150: `Rove.near`. -/
local notation "nearFrom" => (806400 : Int)

variable {r r' s q e t : Ram} {c : Plan.Core} {n : Nat}

private theorem vert_kept : ∀ i ∈ Falling.vert, i ∈ Play.Hurt.kept := by decide

/-- **What is known of him as he is hurt.** -/
structure Hitting (n : Nat) (t r' : Ram) : Prop where
  hit : Injured t r'
  aloft : Aloft t
  rove : Rove t
  arc : Arc n t
  pulled : Pulled t
  swift : Swift t
  low : Low t
  early : 2 * Push.px t < 5612 + n

theorem injured_self (h : Injured t r') : Injured r' r' := ⟨h.task, h.count, h.state, h.scroll, h.small, h.blink, fun _ _ => rfl, h.calm⟩

/-- He is injured in the air: `Rove` behind it. -/
theorem injured_rove (h : Injured t r') (a : Airy t) (v : Rove t) (far : placeR t < nearFrom) (off : t 0xB5 = 1 → (airOf t).p < 0xB000) : Rove r' := by
  have b : r' 0xB5 = t 0xB5 := h.same _ (by decide)
  have w : airOf r' = airOf t := airOf_congr fun i hi => h.same i (vert_kept i (by revert i; decide))
  have p : placeR r' = placeR t := by unfold placeR; rw [h.same 0x6D (by decide), h.same 0x86 (by decide), h.same 0x400 (by decide)]
  refine ⟨fun one => ⟨fun _ => by rw [w]; exact off (b.symm.trans one), fun z => ?_⟩, by rw [b]; exact v.page, fun one up => ?_, by rw [h.speeds]; exact v.sane, fun _ f => absurd f (by rw [p]; omega)⟩
  · rw [h.state] at z; exact absurd z (by decide)
  · have st : t 0x1D ≠ 0 := fun z => by
      have k := up.2.1
      rw [w, (a.row z).2] at k; exact absurd k (by decide)
    rw [w, p]; exact v.lifted (b.symm.trans one) ⟨st, by rw [← w]; exact up.2⟩

/-- **`Low` behind the collision.** -/
theorem low_bends (h : Low q) (B : Bends q e) : Low e := by
  obtain ⟨⟨k3, k4, k1, k2⟩, how⟩ := B
  rcases how with ⟨y, v, f⟩ | ⟨_, v⟩
  · exact h.same (drop_same fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact k3
      · exact y
      · exact k4) (fast_same v f) k1 k2
  · intro _ u
    have := fast_up (q := e) (a := 0xFE) v (by decide)
    rw [show (0xFE : UInt8).toNat = 254 from rfl] at this; omega

/-- **`High` behind the collision**, on the screen. -/
theorem high_bends (K : High q) (hi : tall q ≤ 0x8205FF) (C : Collided q e) (e8 : e 0x0E = 8) (z : q 0xB5 ≠ 0) : High e :=
  (Skies.collided_slow C K.slow e8).high (by rw [(collided_bends C e8).kept.1]; exact z) (Skies.tall_on K hi z (collided_bends C e8).kept.1)

section
variable (x : Strides r s c) (f : FitW r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (left : placeR r < poleFrom) (B : Blow n c.p.ram r')
include x f m z r8 left B

/-- **All that is carried of his heights.** -/
theorem Blow.past (Vr : Rove r) (A : Arc n r) (P : Pulled r) (Sw : Swift r) (Lo : Low r) : ∃ t, Hitting (n + 1) t r' := by
  obtain ⟨e, C, K, U, e8, I⟩ := B.hit
  have mo := f.moved m z x.steered x.moved
  have lo : 4096 ≤ placeR c.p.ram := by have := f.right_of m z x.steered x.moved; have := f.low; omega
  have sm := x.steered.same
  obtain ⟨R, Kq⟩ := rises_wide x f m r8 A.high
  have page := f.low_page m sm r8 x.moved
  have b : Bends c.p.ram e := collided_bends C e8
  obtain ⟨b1, pu⟩ := aside_by1 (Collided.beside C e8).2 (by omega) (by omega)
  have ga := f.gain m z x.steered x.moved pu
  have most := pu.most
  have ple : placeR r' = placeR e := by unfold placeR; rw [I.same 0x6D (by decide), I.same 0x86 (by decide), I.same 0x400 (by decide)]
  have V (i : UInt16) (hi : i ∈ Falling.vert) : r' i = e i := I.same i (vert_kept i hi)
  -- `Swift`, `Low`, `Pulled` and `Aloft` at the enemies
  have sq : Swift c.p.ram := (Sw.same (q := s) fun i hi => sm i (by revert i; decide)).moves (sm.dry (mem_dry m).1) (by rw [sm _ (by decide), r8]; decide) (f.falls sm)
    (A.high.congr fun i hi => sm i (by revert i; decide)) (airOf_congr fun i hi => x.moved.agree i (by revert i; decide))
  have lq : Low c.p.ram := Lo.moves P A.high A.pull R
  have we : Went n c.p.ram e e := ⟨b, b1, pu, .same fun _ _ => rfl, .of_same fun _ _ => rfl⟩
  have se : Swift e := sq.went we
  have le : Low e := low_bends lq b
  have al : Aloft c.p.ram := ⟨(f.air sm).went (by rw [sm _ (by decide)]; exact f.state) (sm.dry (mem_dry m).1) (by rw [sm _ (by decide), r8]; decide) x.moved.agree, x.falls.state⟩
  have ae : Aloft e := C.aloft al x.eight.1 e8
  have ve : Rove e := x.rove_edge f m z r8 Vr left C e8 K U e8 (.inr (.inl fun _ _ => rfl)) (.of_same fun _ _ => rfl)
  have pq : Pulls s c.p.ram := go_pulls ⟨f.air sm, by rw [sm _ (by decide)]; exact f.state⟩ (by rw [sm _ (by decide), r8]; decide) ((sm _ (by decide)).trans z) (sm.dry (mem_dry m).1)
    ⟨x.moved.same, sm.dry (mem_dry m).1, fun _ => x.moved.agree⟩
  have pe : Pulled e := (pq.pulled (P.same (sm _ (by decide)) (sm _ (by decide)))).same b.kept.2.2.1 b.kept.2.2.2
  have hi : tall c.p.ram ≤ 0x8205FF := by
    have p : s 0xB5 ≤ 1 := by rw [sm _ (by decide)]; exact f.page
    have b := page_tall (c := s 0xCE) (m := s 0x416) p
    have nr := tall_move (sm.dry (mem_dry m).1) ((sm _ (by decide)).trans r8) (f.falls sm).state (vok_byte (f.falls sm).speed) (UInt32.le_trans (by decide) b.1) (UInt32.le_trans b.2 (by decide))
    rw [← show tall c.p.ram = tall (moveRam s) from tall_congr fun i hi => x.moved.agree i (by revert i; decide)] at nr
    exact Skies.near_hi nr b.2
  have px : Push.px r' = Push.px e := by unfold Push.px; rw [I.same 0x6D (by decide), I.same 0x86 (by decide)]
  have ea := B.early
  by_cases L : Lofty c.p.ram
  · -- nothing holds him up: `r'` itself
    have F (i : UInt16) (hi : i ∈ floatL) := B.still L i hi
    have pq : placeR r' = placeR c.p.ram := by unfold placeR; rw [F 0x6D (by decide), F 0x86 (by decide), F 0x400 (by decide)]
    have st : r' 0x1D ≠ 0 := by rw [I.state]; decide
    have Kr : High r' := by
      refine ⟨by rw [F 0x70A (by decide), F 0x709 (by decide), F 0x9F (by decide), F 0x433 (by decide)]; exact Kq.pull, by rw [F 0x9F (by decide)]; exact Kq.speed, fun k => absurd k st, ?_⟩
      rw [tall_congr (r := c.p.ram) (r' := r') fun i hi => F i (by revert i; decide), F 0x9F (by decide), F 0x433 (by decide)]; exact Kq.climb
    have G : Went n c.p.ram r' r' := ⟨b.still V, .still fun a ha => F a (by revert a; decide), .inl (Int.le_of_eq pq), .same fun _ _ => rfl, .of_same fun _ _ => rfl⟩
    obtain ⟨W, p28, _⟩ := way_wide A R Kq (r' := r') (.inl (by omega)) (by omega)
    have A' := (settle W Kr p28 page G (fun _ => ⟨st, fun i hi => F i (by revert i; decide), .inl (Int.le_of_eq (fast_same (F _ (by decide)) (F _ (by decide))).symm)⟩) (by omega)).1
    have off : e 0xB5 = 1 → (airOf e).p < 0xB000 := fun one => by
      rcases L with z0 | ⟨_, y, _⟩
      · rw [b.kept.1, z0] at one; exact absurd one (by decide)
      · have y' : e 0xCE < 0x30 := by rw [← V 0xCE (by decide), F 0xCE (by decide)]; exact y
        show cat (e 0xCE) (e 0x416) < 0xB000
        revert y'; generalize e 0xCE = u; generalize e 0x416 = v; intro y'; unfold cat; bv_decide
    exact ⟨r', injured_self I, ae.kept V (.inr (.inl I.state)), injured_rove I ae.toAiry ve (by omega) off, A', pe.same (V _ (by decide)) (V _ (by decide)), se.same fun i hi => V i (by revert i; decide),
      le.same (drop_same fun i hi => V i (by revert i; decide)) (fast_same (V _ (by decide)) (V _ (by decide))) (V _ (by decide)) (V _ (by decide)), by omega⟩
  · -- on the screen and low: the state at the enemies
    have z0 : c.p.ram 0xB5 ≠ 0 := fun k => L (.inl k)
    have one : c.p.ram 0xB5 = 1 := (byte_two page).resolve_left z0
    have F : Arcs.Free c.p.ram → Skips c.p.ram e := fun k => by
      exfalso
      rcases k with k | ⟨h1, ⟨y, h2⟩ | ⟨_, _, h2⟩⟩ | ⟨⟨h1, _⟩, _⟩
      · exact z0 k
      · exact L (.inr ⟨one, y, h2, h1⟩)
      · omega
      · have := h1.1; omega
    obtain ⟨W, p28, _⟩ := way_wide A R Kq (r' := e) ga (by omega)
    exact ⟨e, I, ae, ve, (settle W (high_bends Kq hi C e8 z0) p28 page we F (by omega)).1, pe, se, le, by omega⟩

omit f m z r8 left in
/-- The picture does not change yet, and nobody has been stomped. -/
theorem Blow.calm : r' 0x70B = 0 ∧ r' 0x791 = 0 := by
  obtain ⟨e, C, _, _, e8, I⟩ := B.hit
  refine ⟨(I.same _ (by decide)).trans ((Collided.two C e8 _ (by simp)).trans x.eight.2), I.calm.resolve_right fun k => ?_⟩
  have := List.all_eq_true.1 (by native_decide : (allBytes.all fun u => !Play.Hurt.evens.mem u || u &&& 1 != 1) = true) _ (Smb.Level.Play.mem_allBytes (r' 9))
  rw [B.even, k] at this
  exact absurd this (by decide)

/-- **Over the stairs only a wall takes him left of the screen's edge.** -/
theorem Blow.edged : Perched.Edged r' := by
  intro lo neg
  obtain ⟨e, C, _, _, e8, I⟩ := B.hit
  have mo := f.moved m z x.steered x.moved
  have b : Bends c.p.ram e := collided_bends C e8
  have page := f.low_page m x.steered.same r8 x.moved
  obtain ⟨_, pu⟩ := aside_by1 (Collided.beside C e8).2 (by have := f.right_of m z x.steered x.moved; have := f.low; omega) (by omega)
  have most := pu.most
  have ple : placeR r' = placeR e := by unfold placeR; rw [I.same 0x6D (by decide), I.same 0x86 (by decide), I.same 0x400 (by decide)]
  by_cases L : Lofty c.p.ram
  · -- he is where his movement has put him
    have d := (f.ran m z x.steered x.moved).shown.1
    rw [(Wide.dist_same (r := c.p.ram) (r' := r') fun i hi => B.still L i (by revert i; decide)).1] at neg
    omega
  · have z0 : c.p.ram 0xB5 ≠ 0 := fun k => L (.inl k)
    have one : c.p.ram 0xB5 = 1 := (byte_two page).resolve_left z0
    have y : 0x30 ≤ c.p.ram 0xCE := UInt8.not_lt.1 fun y => L (.inr ⟨one, y, by omega, by omega⟩)
    rw [drop_same (q := r') (s := e) fun i hi => I.same i (vert_kept i (by revert i; decide))]
    exact (Arcs.bends_height b one).2.1 y
end

#print axioms Blow.past
#print axioms Blow.edged
#print axioms Blow.calm
end Smb.Level.Surface.Steer
