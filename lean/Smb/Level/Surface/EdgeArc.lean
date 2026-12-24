import Smb.Level.Surface.EdgeComes
import Smb.Level.Surface.ArcTick

/-!
# Nobody gets over the pole's top, also at the screen's edges

* `edge_arc_tick`: `arc_tick` with `FitE` for `Fit8`. Left of pixel 3090 `FitE` is `FitW` (`FitW.short`). It ends as `TurnsW`: with the gain of `FitW.gain`.
* `edge_arcs`: `edge_comes`, and nobody gets over the top: under control he is left of pixel 3162 again, with `Arc`, `Ahead`, and `Coming` if he has jumped.

`went_by`, `skips_by`: `went` and `skips` from what they use of `Fit8`: `Clear` at the enemies, and `Site` at the pole's columns.
-/

/-! ## The numbers of 1-1

Places are in 1/256 pixel. -/

/-- Pixel 2870: from here on `Arc` says more than `High`. -/
local notation "hills" => 734720
/-- Pixel 3009.5: the goombas are left of him. -/
local notation "begin_" => 770432
/-- Pixel 3090: from here on he is not at the screen's left edge. -/
local notation "clear" => 791040
/-- Pixel 3153.5: from here on a frame can take him to the pole. -/
local notation "beside_" => 807296
/-- Pixel 3158: the pole is in his reach. -/
local notation "touch" => 808448
/-- Pixel 3162: the middle of the pole. -/
local notation "mast" => 809472

namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Steer Smb.Level.Fall Smb.Level.Surface.Soon Smb.Level.Surface.Skies
open Smb.Level.Surface.Falling (Collided Downed)
open Smb.Level.Room (lower)
open Smb.Bound.SpeedLink (hc speedOk)
open Smb.Routine.EnemyBox (at16)
set_option maxRecDepth 12000

variable {n : Nat} {r s q e r' : Ram} {c c' d : Plan.Core}

/-! ## From the start of the frame to the collision -/

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ Steer.foes := by
  have : (allKept.held.all fun i => Steer.foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem kept_out : ∀ i ∈ allKept.held, i < 0x800 ∧ inRanges moveRanges i = false := by
  have : (allKept.held.all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges moveRanges a = false := by decide

/-- **From the start of a frame to the collision**, or a paused frame: `hill_stride` anywhere on the screen, with any cells of the map that a frame leaves alone. -/
theorem stride_unseen {l : List UInt16} (F : Follows l) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : FitW c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) :
    Thru late.spec [] c fun c' => Halted c.p.ram c' ∨ ∃ s, Strides c.p.ram s c' ∧ (∀ a ∈ l, c'.p.ram a = c.p.ram a) ∧ Unseen c'.p.ram := by
  refine (to_routine_with F h hf h2 m (steer_has e8 z z7)).bind fun c1 k => ?_
  rcases k with ⟨k, _, _⟩ | ⟨k, _, k9, kl⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) (.inl k)
  have sm : Same c.p.ram c1.p.ram := k.same
  have eng : c1.p.ram 0x0E = 8 := (sm _ (by decide)).trans e8
  have st := steer_has eng ((sm _ (by decide)).trans z) ((sm _ (by decide)).trans z7)
  refine (Thru.drop (boxes_off k.here k.stack eng (f.steady m sm z))).mono fun c2 ⟨⟨⟨h', k2, m2⟩, bx⟩, un⟩ => .inr ⟨c1.p.ram, ?_, fun a ha => ?_, un⟩
  · exact {
      here := h', stack := k2, steered := ⟨sm, k.ticks⟩, moved := m2, box := bx
      steer := st.same fun d hd => by
        simp only [stSteer, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> exact m2.same _ (by decide) (by decide)
      base := fun i hi => (m2.same i (saved_out i hi).1 (saved_out i hi).2).trans (k.saved i hi)
      held := fun i hi => (m2.same i (kept_out i hi).1 (kept_out i hi).2).trans (sm i (foe_cell (foe_kept i hi)))
      falls := by
        have g : Fall.Falls (moveRam c1.p.ram) := by
          rw [Stride.moveRam_eq]
          exact move_falls' (sm.dry (mem_dry m).1) (f.falls sm) (by rw [eng]; decide)
        exact g.congr fun i hi => m2.agree i (by revert i; decide)
      turn := (m2.same _ (by decide) (by decide)).trans k9
      free := (m2.same _ (by decide) (by decide)).trans ((sm _ (by decide)).trans z7) }
  · have o := F.clear a ha
    exact (m2.same a o.1 o.2.2.1).trans (kl a ha)

theorem hill_stride_wide {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : FitW c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) :
    Thru late.spec [] c fun c' => Halted c.p.ram c' ∨ ∃ s, Strides c.p.ram s c' ∧ (∀ a ∈ hillCells, c'.p.ram a = c.p.ram a) ∧ Unseen c'.p.ram :=
  stride_unseen hill_follows h hf h2 m f e8 z z7

/-- `rises` anywhere on the screen. -/
theorem rises_wide (x : Strides r s c) (f : FitW r) (m : late.Mem r) (r8 : r 0x0E = 8) (K : High r) : Rise r c.p.ram ∧ High c.p.ram := by
  have h := x.steered.same
  have d := h.dry (mem_dry m).1
  have s8 : s 0x0E = 8 := (h _ (by decide)).trans r8
  have Ks : High s := K.congr fun i hi => h i (by revert i; decide)
  have ps : s 0xB5 ≤ 1 := by rw [h _ (by decide)]; exact f.page
  have fa := f.falls h
  have R := rise d s8 fa Ks ps (fun z => ((f.air h).row z).2) fun z =>
    (f.ground h (by have := Ks.stands z; revert this ps; generalize s 0xB5 = u; intro a b; bv_decide)).floor z
  exact ⟨R.congr fun i hi => ⟨(h i (by revert i; decide)).symm, x.moved.agree i (by revert i; decide)⟩,
    (Ks.move d s8 fa ps).congr fun i hi => x.moved.agree i (by revert i; decide)⟩

/-! ## From the collision to the end of the frame -/

/-- `clear_of_place` anywhere on the screen. -/
theorem clear_wide (f : FitW r) (m : late.Mem r) (z : r 0x70B = 0) (st : Steered r s) (mv : Steer.Moved s q) (bx : Boxed q) (sc : ∀ a ∈ boxed8, e a = q a) (e8 : e 0x0E = 8) (b : By1 q e)
    (lo : 256 ≤ placeR q) (hi : placeR q < 1048576) (far : 5612 + n ≤ 2 * Push.px e) : ∃ m, Clear n m e := by
  have h := st.same
  have R := f.ran m z st mv
  have ed : Stride.edge (hc s) = true := by rw [h.edge]; exact f.edge
  have wo : (hc s).L < 0xFF00 := by rw [h.left]; exact f.world
  have sp : speedOk (s 0x57) = true := by rw [h _ (by decide)]; exact f.speed
  obtain ⟨lock, lr, hm⟩ := Stride.hc_move (h.dry (mem_dry m).1).spring
  have st := Stride.stride_c (hc s) (Stride.speed s) lock lr 0 (Stride.speed_ok sp) ed wo
  simp only at st
  rw [← hm] at st
  obtain ⟨_, st1, _, _⟩ := st
  have eL : (hc (moveRam s)).L = edge16 q := by unfold edge16; rw [mv.agree 0x71A (by decide), mv.agree 0x71C (by decide)]; rfl
  have eR : (hc (moveRam s)).R = at16 (q 0x71B) (q 0x71D) := by rw [mv.agree 0x71B (by decide), mv.agree 0x71D (by decide)]; rfl
  have st1 : at16 (q 0x71B) (q 0x71D) = edge16 q + 255 := by
    unfold Stride.edge at st1
    simp only [Bool.and_eq_true, beq_iff_eq] at st1
    rw [← eR, ← eL]; exact st1.1
  have ee : edge16 e = edge16 q := by unfold edge16; rw [sc 0x71A (by decide), sc 0x71C (by decide)]
  have pq : 1 ≤ Push.px q ∧ Push.px q < 4096 := by
    have := (q 0x400).toNat_lt
    rw [px_place] at lo hi; omega
  have nq : (at16 (q 0x6D) (q 0x86)).toNat = Push.px q := px_at q
  have ne : (at16 (e 0x6D) (e 0x86)).toNat = Push.px e := px_at e
  have dq : Wide.dist q = (Push.px q : Int) - (edge16 q).toNat := rfl
  have sh := R.shown
  rw [dq] at sh
  obtain ⟨_, b⟩ := b
  refine ⟨at16 (q 0x6D) (q 0x86), e8, ⟨?_, ?_, ?_, ?_, ?_⟩, by rw [ne]; exact far⟩
  · unfold Boxed HisBox at bx; unfold HisBox
    rw [ee, sc 0x4AC (by decide), sc 0x4AE (by decide)]; exact bx
  · rw [ee]
    have l : edge16 q ≤ at16 (q 0x6D) (q 0x86) := UInt16.le_iff_toNat_le.2 (by rw [nq]; omega)
    refine ⟨l, UInt16.le_iff_toNat_le.2 ?_⟩
    rw [UInt16.toNat_sub_of_le _ _ l, nq]; show _ ≤ 239; omega
  · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, ne, nq, show (1 : UInt16).toNat = 1 from rfl]; omega
  · rw [ee, sc 0x71B (by decide), sc 0x71D (by decide)]; exact st1
  · rw [UInt16.lt_iff_toNat_lt, nq, show (0x4000 : UInt16).toNat = 16384 from rfl]; omega

theorem went_tail_by (hn : n ≤ 5000) (cl : ∀ {e : Ram}, (∀ a ∈ boxed8, e a = c.p.ram a) → e 0x0E = 8 → By1 c.p.ram e → 5612 + n ≤ 2 * Push.px e → ∃ m, Clear n m e)
    (h : Here 0xAEF6 0xF9 .top d) (b : Has bodyC d.p.ram) (H : Herd n n d.p.ram) (sr : ∀ i ∈ saved, d.p.ram i = r i) (e8 : d.p.ram 0x0E = 8) (z : d.p.ram 0x70B = 0) (z7 : d.p.ram 0x747 = 0)
    (w : Armed d.p.ram) (un : Unseen d.p.ram) (sc : ∀ a ∈ boxed8, d.p.ram a = c.p.ram a) (B : Bends c.p.ram d.p.ram) (b1 : By1 c.p.ram d.p.ram) (pu : Pushes c.p.ram d.p.ram) :
    Thru late.spec V d (late.Ran (fun _ r' => r' 0x0E = 8 → ∃ e, Went n c.p.ram e r') r) :=
  (half_meets hn h b H e8 z z7 w un fun far => cl sc e8 b1 far).mono fun _ R =>
    ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), fun k => ⟨_, B, b1, pu, (R.rel k).1, (R.rel k).2⟩⟩

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ [0x0E, 0x70B, 0x747, 0x791, 0x3D0, 0xCE, 0xB5, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x6D, 0x86, 0x400]).all
    fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide
private theorem two_kept : ∀ a ∈ wholeOf 0 ++ wholeOf 1, a ∈ allKept.held := fun _ ha => List.mem_append_left _ ha

/-- **From the collision to the end of the frame**, anywhere. -/
theorem went_by (hn : n ≤ 5000) (x : Strides r s c)
    (cl : ∀ {e : Ram}, (∀ a ∈ boxed8, e a = c.p.ram a) → e 0x0E = 8 → By1 c.p.ram e → 5612 + n ≤ 2 * Push.px e → ∃ m, Clear n m e) (w : Rested r) (H : Herd n n r) (un : Unseen c.p.ram)
    (lo : 256 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 1048576) : Thru late.spec V c (late.Ran (fun _ r' => r' 0x0E = 8 → ∃ e, Went n c.p.ram e r') r) := by
  by_cases zero : c.p.ram 0xB5 = 0
  · have bh := behind_of x.stack x.steer
    have kc : Has skyC c.p.ram := fun d hd => by
      simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [VS.mem, zero]
      · exact bh _ (by simp [Falling.behindC, Falling.homeC])
      · exact bh _ (by simp [Falling.behindC, Falling.homeC])
    refine (sky_run x.here kc).bind fun d ⟨h', s', _⟩ => ?_
    have e := clear_of s' sky_out
    have at_ : ∀ a ∈ ([0x6D, 0x86, 0x400] : List UInt16), d.p.ram a = c.p.ram a := fun a ha => e a (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp)
    refine went_tail_by hn cl h' (fun (y : UInt16 × VS) hy => ?_) (H.same fun a ha => (e a (by simp [ha])).trans (x.held a ha)) (fun a ha => (e a (by simp [ha])).trans (x.base a ha))
      ((e _ (by simp)).trans x.eight.1) ((e _ (by simp)).trans x.eight.2) ((e _ (by simp)).trans x.free)
      (armed_of w ((e _ (by simp)).trans x.stomp) fun k hk g => Falling.Untouched.downed hk (fun a ha => (e a (by simp [two_kept a ha])).trans (x.held a (two_kept a ha))) g)
      (fun a b => by rw [e _ (by simp)] at a b ⊢; exact un a b) (fun a ha => e a (by simp [ha]))
      ((Bends.refl _).still fun i hi => e i (by simp only [Falling.vert, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      (.still at_) (.inl (Int.le_of_eq (by unfold placeR; rw [at_ 0x6D (by simp), at_ 0x86 (by simp), at_ 0x400 (by simp)])))
    rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (List.mem_map_of_mem hy)))))]
    exact bh y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))
  · refine (Falling.collide_run Falling.run_checked x.here (behind_of x.stack x.steer)).bind fun d ⟨h, b, sv, C⟩ => ?_
    have sr (i : UInt16) (hi : i ∈ saved) : d.p.ram i = r i := (sv i hi).trans (x.base i hi)
    have Hd := C.herd (H.same x.held)
    have gone {u : UInt8} (hu : u = 3 ∨ u = 4 ∨ u = 6) (e : d.p.ram 0x0E = u) : Thru late.spec V d (late.Ran (fun _ r' => r' 0x0E = 8 → ∃ e, Went n c.p.ram e r') r) := by
      refine (else_half hn hu h b Hd e).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), fun k => ?_⟩
      obtain ⟨_, o | ⟨o | ⟨_, o⟩, _⟩⟩ := R.rel
      · exact absurd k o.1.ne
      · rw [k] at o; subst o; exact absurd hu (by decide)
      · rw [k] at o; exact absurd o (by decide)
    rcases Collided.mode C x.eight.1 with e | e | e | e
    · have two := Collided.two C e
      have fast := Collided.fast C e
      have B := collided_bends C e
      obtain ⟨b1, pu⟩ := aside_by1 (Collided.beside C e).2 lo (by omega)
      exact went_tail_by hn cl h b Hd sr e ((two _ (by simp)).trans x.eight.2) ((fast _ (by decide)).trans x.free)
        (armed_of w ((two _ (by simp)).trans x.stomp) fun k hk g => (Falling.Collided.untouched C).downed hk (x.downed hk g))
        (fun a => absurd (B.kept.1.symm.trans a) zero) (fun a ha => fast a (by revert a; decide)) B b1 pu
    · exact gone (.inl rfl) e
    · exact gone (.inr (.inr rfl)) e
    · exact gone (.inr (.inl rfl)) e

private def carried : List UInt16 := allKept.held ++ [0x0E, 0x70B, 0x747, 0x791, 0xB5, 0xCE, 0x416, 0x9F, 0x433]
private theorem carried_out : (carried.all fun a => decide (a < 0x800) && !inRanges hillW a) = true := by native_decide
private theorem hit_out : (allKept.held ++ [0x70B, 0x747, 0x791]).all (fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
private theorem all_carried : ∀ a ∈ (0x1D : UInt16) :: carried, a ∈ all := by
  have : ((0x1D : UInt16) :: carried).all (fun a => all.contains a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha

theorem skips_by (hn : n ≤ 5000) (x : Strides r s c) (site : AtPost c.p.ram → Site c.p.ram ∧ Soft4 c.p.ram) (m : late.Mem r) (w : Rested r) (H : Herd n n r) (hl : HillsBy 19712 c.p.ram) (F : Free c.p.ram)
    (page : c.p.ram 0xB5 ≤ 1) (K : c.p.ram 0xB5 = 0 → c.p.ram 0x1D ≠ 0) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 8 → Skips c.p.ram c'.p.ram) := by
  have dry : c.p.ram 0x704 = 0 := (x.moved.same _ (by decide) (by decide)).trans (x.steered.same.dry (mem_dry m).1).swim
  by_cases zero : c.p.ram 0xB5 = 0
  · have bh := behind_of x.stack x.steer
    have kc : Has skyC c.p.ram := fun d hd => by
      simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [VS.mem, zero]
      · exact bh _ (by simp [Falling.behindC, Falling.homeC])
      · exact bh _ (by simp [Falling.behindC, Falling.homeC])
    refine (sky_run x.here kc).bind fun d ⟨h', s', s1⟩ => ?_
    have e := clear_of s' sky_out
    have sl : fast d.p.ram = fast c.p.ram := by unfold fast; rw [e 0x9F (by simp), e 0x433 (by simp)]
    refine skip_tail hn h' (fun (y : UInt16 × VS) hy => ?_) (H.same fun a ha => (e a (by simp [ha])).trans (x.held a ha))
      ((e _ (by simp)).trans x.eight.1) ((e _ (by simp)).trans x.eight.2) ((e _ (by simp)).trans x.free)
      (armed_of w ((e _ (by simp)).trans x.stomp) fun k hk g => Falling.Untouched.downed hk (fun a ha => (e a (by simp [two_kept a ha])).trans (x.held a (two_kept a ha))) g)
      ⟨?_, fun i hi => e i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> simp), .inl (Int.le_of_eq sl.symm)⟩ (.inr (Int.le_of_eq sl.symm))
    · rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (List.mem_map_of_mem hy)))))]
      exact bh y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))
    · rcases s1 with g | g | g <;> rw [g]
      · exact K zero
      · decide
      · decide
  have one : c.p.ram 0xB5 = 1 := by revert zero page; generalize c.p.ram 0xB5 = u; intro a b; bv_decide
  rcases F with F | F | ⟨p, y⟩
  · exact absurd F zero
  · refine (hill_run x.here x.stack hl ⟨x.eight.1, one, x.falls.state, dry⟩ F).bind fun c3 ⟨h3, k3, st, hm⟩ => (from_collision_time h3 k3).bind fun c4 ⟨h4, b, a4, _⟩ => ?_
    have o := clear_of hm carried_out
    have e (i : UInt16) (hi : i ∈ carried) : c4.p.ram i = c.p.ram i := (a4 i (all_carried i (List.mem_cons_of_mem _ hi))).trans (o i hi)
    have ek (i : UInt16) (hi : i ∈ allKept.held) : c4.p.ram i = r i := (e i (by simp [carried, hi])).trans (x.held i hi)
    have sl : fast c4.p.ram = fast c.p.ram := by unfold fast; rw [e 0x9F (by simp [carried]), e 0x433 (by simp [carried])]
    exact skip_tail hn h4 b (H.same ek) ((e _ (by simp [carried])).trans x.eight.1) ((e _ (by simp [carried])).trans x.eight.2) ((e _ (by simp [carried])).trans x.free)
      (armed_of w ((e _ (by simp [carried])).trans x.stomp) fun k hk g => Falling.Untouched.downed hk (fun a ha => ek a (two_kept a ha)) g)
      ⟨by rw [a4 _ (all_carried _ List.mem_cons_self)]; rcases st with st | st <;> rw [st] <;> decide,
        fun i hi => e i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> simp [carried]), .inl (Int.le_of_eq sl.symm)⟩ (.inr (Int.le_of_eq sl.symm))
  · obtain ⟨si, so⟩ := site p
    refine (the_hit x.here x.stack si so).bind fun c3 ⟨h3, k3, hit, hm⟩ => (from_collision_time h3 k3).bind fun c4 ⟨h4, b, a4, _⟩ => ?_
    have o := clear_of hm hit_out
    have ek (i : UInt16) (hi : i ∈ allKept.held) : c4.p.ram i = r i :=
      ((a4 i (all_carried i (by simp [carried, hi]))).trans (o i (by simp [hi]))).trans (x.held i hi)
    cases hit with
    | free off cc =>
      have ab : Smb.Level.Surface.Above c.p.ram := (near_of si so).resolve_left fun k => u8_absurd y k.y1
      have e (i : UInt16) (hi : i ∈ (0x1D : UInt16) :: carried) (o : bgcOut i = false) : c4.p.ram i = collided c.p.ram i := (a4 i (all_carried i hi)).trans (cc i o)
      have e8 : c4.p.ram 0x0E = 8 := (e _ (by simp [carried]) (by decide)).trans ((above_same ab (by decide) (by decide) (by decide)).trans x.eight.1)
      obtain ⟨en, _, a⟩ := ab.air
      have v9 : c4.p.ram 0x9F = c.p.ram 0x9F ∨ (0x80 ≤ c.p.ram 0x9F ∧ c4.p.ram 0x9F = 1) := by
        rw [e _ (by simp [carried]) (by decide), ab.behind (by decide), a.keeps9]
        have := head_cases (bgcPre c.p.ram) (bgcY (bgcPre c.p.ram))
        rwa [bgcPre_other c.p.ram (by decide) (by decide)] at this
      have v4 : c4.p.ram 0x433 = c.p.ram 0x433 := (e _ (by simp [carried]) (by decide)).trans (above_same ab (by decide) (by decide) (by decide))
      have sl : fast c.p.ram ≤ fast c4.p.ram := by
        unfold fast; rw [v4]
        rcases v9 with k | ⟨k, k1⟩
        · rw [k]; exact Int.le_refl _
        · rw [k1]
          have a1 : 0x8000 ≤ cat (c.p.ram 0x9F) (c.p.ram 0x433) := Soon.cat_up k
          have a2 : cat 1 (c.p.ram 0x433) < 0x8000 := by unfold cat; bv_decide
          unfold signed
          rw [ite_eq_right (fun h => u16_absurd h a1), ite_eq_left a2]
          have := (cat (c.p.ram 0x9F) (c.p.ram 0x433)).toNat_lt
          omega
      refine skip_tail hn h4 b (H.same ek) e8 (((a4 _ (all_carried _ (by simp [carried]))).trans (o _ (by simp))).trans x.eight.2)
        (((a4 _ (all_carried _ (by simp [carried]))).trans (o _ (by simp))).trans x.free)
        (armed_of w (((a4 _ (all_carried _ (by simp [carried]))).trans (o _ (by simp))).trans x.stomp) fun k hk g => Falling.Untouched.downed hk (fun a ha => ek a (two_kept a ha)) g)
        ⟨?_, fun i hi => ?_, .inl sl⟩ (.inr sl)
      · rw [e _ (by simp) (by decide), ab.behind (by decide), a.keeps (by decide)]; exact st_pre en
      · refine (e i ?_ (by revert i; decide)).trans (above_same ab (by revert i; decide) (by revert i; decide) (by revert i; decide))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> simp [carried]
    | pole on held =>
      obtain ⟨u, v, _, ev, k⟩ := held
      have e4 : c4.p.ram 0x0E = 4 := (a4 _ (all_carried _ (by simp [carried]))).trans (by rw [← ev]; exact k.routine)
      refine (else_half hn (.inr (.inl rfl)) h4 b (H.same ek) e4).mono fun c' R => ⟨R.here.pc, fun e8 => ?_⟩
      rcases R.rel.2 with k | ⟨k | ⟨_, k⟩, _⟩
      · exact absurd e8 k.1.ne
      · rw [k] at e8; exact absurd e8 (by decide)
      · rw [k] at e8; exact absurd e8 (by decide)

/-! ## One step, with the gain of `FitW.gain` -/

/-- `r` at the place `P`. -/
def movedTo (P : Nat) (r : Ram) : Ram := fun i => if i = 0x6D then (P / 65536).toUInt8 else if i = 0x86 then (P / 256).toUInt8 else if i = 0x400 then P.toUInt8 else r i

theorem movedTo_place {P : Nat} (h : P < 16777216) : placeR (movedTo P r) = P := by
  have a : movedTo P r 0x6D = (P / 65536).toUInt8 := rfl
  have b : movedTo P r 0x86 = (P / 256).toUInt8 := rfl
  have c : movedTo P r 0x400 = P.toUInt8 := rfl
  unfold placeR
  rw [a, b, c]
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  omega
theorem movedTo_keep {P : Nat} (i : UInt16) (hi : i ∈ ([0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D] : List UInt16)) : movedTo P r i = r i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **`way_of` where the screen's edge may take him along.** All bounds of `Arc` are whole or half pixels, so two pixels are no more than 640. -/
theorem way_wide (A : Arc n r) (R : Rise r q) (K : High q) (hp : placeR r' ≤ placeR r + 640 ∨ Rimmed r r') (hi : placeR r < 16000000) :
    Way n q (placeR r') ∧ 0x28 ≤ (q 0x70A).toNat ∧ (hills ≤ placeR r → drop r ≤ drop q + 1535) := by
  by_cases near : placeR r' ≤ placeR r + 640
  · exact way_of A R K near
  have rim := hp.resolve_left near
  have up : placeR r' < 256 * (placeR r / 256 + 3) := by
    have g := rim.2
    rw [px_place, px_place]
    have := (r' 0x400).toNat_lt; have := (r 0x400).toNat_lt; omega
  have r0 : 0 ≤ placeR r := by unfold placeR; omega
  obtain ⟨P, eP⟩ : ∃ P : Nat, (P : Int) = placeR r' - 640 := ⟨(placeR r' - 640).toNat, by omega⟩
  have pp : placeR (movedTo P r) = placeR r' - 640 := by rw [movedTo_place (by omega), eP]
  have k (i : UInt16) (hi : i ∈ ([0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D] : List UInt16)) := movedTo_keep (P := P) (r := r) i hi
  have dd : drop (movedTo P r) = drop r := drop_same fun i hi => k i (by revert i; decide)
  have ff : fast (movedTo P r) = fast r := fast_same (k _ (by decide)) (k _ (by decide))
  have A' : Arc n (movedTo P r) := by
    refine ⟨A.high.congr fun i hi => k i (by revert i; decide), by rw [k _ (by decide)]; exact A.pull, fun far => ?_⟩
    rw [pp] at far
    obtain ⟨S, B⟩ := A.rest (by omega)
    refine ⟨fun z => ?_, ?_⟩
    · obtain ⟨a, b⟩ := S ((k 0x1D (by decide)).symm.trans z)
      rw [dd, pp]; exact ⟨a, fun h => b (by omega)⟩
    · rcases B with B | ⟨k', j, B, l⟩
      · exact .inl (B.congr dd ff)
      · refine .inr ⟨k', j, B.congr dd (Int.le_of_eq ff.symm) (k _ (by decide)) (k _ (by decide)), ?_⟩
        rw [pp]
        cases k' <;> simp only [Kind.reach] at l ⊢ <;> omega
  obtain ⟨a, b, w⟩ := way_of (r' := r') A' (R.congr fun i hi => ⟨k i hi, rfl⟩) K (by rw [pp]; omega)
  exact ⟨a, b, fun far => by have := w (by rw [pp]; omega); rwa [dd] at this⟩

/-- **What a tick does to him**, if he is still under control behind it: `Turns`, with the gain of `FitW.gain`. -/
inductive TurnsW (n : Nat) (r r' : Ram) : Prop
  | paused (same : ∀ a ∈ all, r' a = r a)
  | goes (arc : Arc (n + 1) r') (high : placeR r' ≤ placeR r + 640 ∨ Rimmed r r') (low : hills ≤ placeR r → drop r ≤ drop r' + 5375)

theorem edge_body (hn : n ≤ 5000) (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (m : late.Mem c.p.ram)
    (S : Falling.Sound c.p.ram) (f : FitE c.p.ram) (H : Herd n n c.p.ram) (A : Arc n c.p.ram) (hl : Hills c.p.ram) (hi : placeR c.p.ram < 815232) :
    Thru late.spec [] c (late.Ran (fun r r' => r' 0x0E = 8 → High r' → TurnsW n r r') c.p.ram) := by
  obtain ⟨e8, z7, z⟩ := S.play
  refine (hill_stride_wide h hf h2 m f.toFitW e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, kl, un⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) ⟨k.here, k.flags, k.mem, k.two, k.saved, fun _ _ => .paused k.same⟩
  have mo := f.moved m z x.steered x.moved
  have lo : 4096 ≤ placeR c1.p.ram := by have := f.right_of m z x.steered x.moved; have := f.low; omega
  have hl' := HillsBy.moved hl kl mo.1 mo.2
  obtain ⟨R, K⟩ := rises_wide x f.toFitW m e8 A.high
  have page := f.low_page m x.steered.same e8 x.moved
  have one := went_by hn x (fun sc e8 b far => clear_wide f.toFitW m z x.steered x.moved x.box sc e8 b (by omega) (by omega) far) S.quiet H un (by omega) (by omega)
  have fin {r' : Ram} {e : Ram} (G : Went n c1.p.ram e r') (F : Free c1.p.ram → Skips c1.p.ram r') (K' : High r') : TurnsW n c.p.ram r' := by
    have hp : placeR r' ≤ placeR c.p.ram + 640 ∨ Rimmed c.p.ram r' := by
      refine f.gain m z x.steered x.moved ?_
      unfold Pushes; rw [show placeR r' = placeR e from place_drift G.drift]; exact G.push
    obtain ⟨W, pq, dr⟩ := way_wide A R K hp (by omega)
    obtain ⟨A', d2⟩ := settle W K' pq page G F (by omega)
    exact .goes A' hp fun k => by have := dr k; omega
  by_cases F : Free c1.p.ram
  · refine Thru.drop ((one.both (skips_by hn x (f.site m z x.steered x.moved e8) m S.quiet H hl' F page fun a b => K.stands b a) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)).mono ?_)
    rintro c' ⟨R, _, sk⟩
    exact ⟨R.here, R.flags, R.mem, R.two, R.same, fun k K' => by obtain ⟨e, G⟩ := R.rel k; exact fin G (fun _ => sk k) K'⟩
  · exact Thru.drop (one.mono fun c' R => ⟨R.here, R.flags, R.mem, R.two, R.same, fun k K' => by obtain ⟨e, G⟩ := R.rel k; exact fin G (fun x => absurd x F) K'⟩)

/-- **One tick keeps `Arc`**, for a Mario of any size, anywhere on the screen, left of pixel 3184.5. -/
theorem edge_arc_tick (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitE c.p.ram) (H : Herd n n c.p.ram) (A : Arc n c.p.ram) (hl : Hills c.p.ram)
    (hi : placeR c.p.ram < 815232) : ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → TurnsW n c.p.ram c'.p.ram := fun m c' t e8 =>
  ((late_tick E fun d h hf e => edge_body hn h hf (by rw [e]; exact E.ram.two) (by rw [e]; exact E.ram.mem) (by rw [e]; exact S) (by rw [e]; exact f) (by rw [e]; exact H)
    (by rw [e]; exact A) (by rw [e]; exact hl) (by rw [e]; exact hi)).2 m c' t).2.ram.2 e8
    (High.frame Falling.run_checked hn E S H f.page A.high m c' t e8)

/-- Left of pixel 3090 `FitE` asks for no more than `FitW`. -/
theorem _root_.Smb.Level.Surface.Steer.FitW.short (f : FitW r) (h : placeR r < clear) : FitE r := { f with map := fun k => by omega, gap := fun k => by omega }

/-! ## By the pole -/

/-- **He does not get past pixel 3162 under control**: `arc_front`. -/
theorem edge_arc_front (hn : n ≤ 401) (A : Arc n r) (f : FitE r) (page' : r' 0xB5 ≤ 1) (T : TurnsW n r r') (F : Steer.Ahead r) (P : Past r r') (hi : placeR r < mast) :
    placeR r' < mast ∧ Steer.Ahead r' := by
  cases T with
  | paused same => exact arc_front hn A f.page page' (.paused same) F P hi
  | goes A' high low =>
    rcases high with high | rim
    · exact arc_front hn A f.page page' (.goes A' high low) F P hi
    · have b : placeR r < clear := Int.not_le.1 fun k => by have := f.gap k; have := rim.1; omega
      have a := rim.most
      exact ⟨by omega, (P F hi).1 (by omega)⟩

/-- **`edge_comes`, and nobody gets over the top**: if he is still under control behind the tick, he is in front of pixel 3162 again, with everything that is carried. -/
theorem edge_arcs (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitE c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram) (K : Comer c.p.ram)
    (S240 : Shoved c.p.ram) (F : Steer.Ahead c.p.ram) (O : Cleared c.p.ram) (A : Arc n c.p.ram) (hl : Hills c.p.ram) (lo : begin_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < mast)
    (ways : ∀ q : Ram, (∀ a ∈ Falling.restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Falling.Overhead q ∧ Falling.Soled q)
    (whole : beside_ ≤ placeR c.p.ram → Whole c.p.ram) (brisk : beside_ ≤ placeR c.p.ram → c.p.ram 0xB5 = 1 → FrontOf.Brisk (footOf c.p.ram)) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ (NextR n c c' ∨ Rims n c c') ∧
      (c'.p.ram 0x0E = 8 → placeR c'.p.ram < mast ∧ Steer.Ahead c'.p.ram ∧ Rove c'.p.ram ∧ ((c'.p.ram 0x709, c'.p.ram 0x70A) ∈ FrontOf.pulls → Coming c'.p.ram) ∧
        ((Same c.p.ram c'.p.ram ∧ Arc n c'.p.ram) ∨ (Herd (n + 1) (n + 1) c'.p.ram ∧ Arc (n + 1) c'.p.ram))) := by
  have t := edge_comes hn E S f H v K S240 F O lo hi ways whole brisk
  refine ⟨t.1, fun m c' y => ?_⟩
  obtain ⟨a, b, N, P⟩ := t.2 m c' y
  refine ⟨a, b, N, fun e8 => ?_⟩
  have T := edge_arc_tick (by omega) E S f H A hl (by omega) m c' y e8
  have go (V : Rove c'.p.ram) (K : (Same c.p.ram c'.p.ram ∧ Arc n c'.p.ram) ∨ (Herd (n + 1) (n + 1) c'.p.ram ∧ Arc (n + 1) c'.p.ram)) :=
    have k := edge_arc_front hn A f V.page T F (P e8).1 hi
    (⟨k.1, k.2, V, (P e8).2, K⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  have on (V : Rove c'.p.ram) (Hr : Herd (n + 1) (n + 1) c'.p.ram) := go V (.inr ⟨Hr, by
    cases T with
    | paused same => exact (A.same fun i hi => same i (all_cell (by revert i; decide))).wait
    | goes A' _ _ => exact A'⟩)
  rcases N with N | N
  · cases N with
    | paused _ V same _ => exact go V (.inl ⟨same, A.same fun i hi => same i (by revert i; decide)⟩)
    | goes _ V Hr _ _ _ => exact on V Hr
    | hurt _ o => exact absurd e8 o.ne
    | leaves _ o => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))
    | grabs _ o _ => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))
  · exact on N.rove N.herd

#print axioms edge_arc_tick
#print axioms edge_arcs
end Smb.Level.Surface.Arcs
