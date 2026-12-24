import Smb.Level.Surface.ArcCross
import Smb.Level.Surface.ArcMeets
import Smb.Level.Surface.ArcBends
import Smb.Level.Surface.ArcTable
import Smb.Level.Surface.FairDeep

/-!
# From the collision to the end of the frame, for his height

`q` is behind his movement, `r'` at the end of the frame, if he is still under control there. Two things are known of the same run, and joined at its end:

* `Went n q r'`, anywhere: the collision has left his height and speed or stopped his rise (`Bends`), and perhaps he has stomped a goomba (`Meets`); how far a wall has pushed him.
* `Skips q r'`, where there is nothing to land on (`Free q`): he is in the air, at the same height, and not faster upwards, but for a stomp.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Steer Smb.Level.Fall Smb.Level.Surface.Soon
open Smb.Level.Surface.Falling (Collided Downed)
open Smb.Level.Room (lower)
set_option maxRecDepth 12000

variable {n : Nat} {r s q e r' : Ram} {c d : Plan.Core}

structure Went (n : Nat) (q e r' : Ram) : Prop where
  bends : Bends q e
  by1 : By1 q e
  push : Pushes q e
  meets : Meets n e r'
  drift : Drift e r'

/-- He is in the air at the same height, and not faster upwards, but for a stomp. -/
structure Skips (q r' : Ram) : Prop where
  air : r' 0x1D ≠ 0
  high : ∀ i ∈ ([0xB5, 0xCE, 0x416] : List UInt16), r' i = q i
  slow : fast q ≤ fast r' ∨ r' 0x9F = 0xFC

/-- Nothing to land on. -/
def Free (q : Ram) : Prop := q 0xB5 = 0 ∨ Bald q ∨ (AtPost q ∧ q 0xCE < 0xA0)

/-! ## `Went` -/

theorem went_tail (hn : n ≤ 5000) (x : Strides r s c) (f : Fit7 r) (m : late.Mem r) (lo : 256 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 1048576)
    (h : Here 0xAEF6 0xF9 .top d) (b : Has bodyC d.p.ram) (H : Herd n n d.p.ram) (sr : ∀ i ∈ saved, d.p.ram i = r i) (e8 : d.p.ram 0x0E = 8) (z : d.p.ram 0x70B = 0) (z7 : d.p.ram 0x747 = 0)
    (w : Armed d.p.ram) (un : Unseen d.p.ram) (sc : ∀ a ∈ boxed8, d.p.ram a = c.p.ram a) (B : Bends c.p.ram d.p.ram) (b1 : By1 c.p.ram d.p.ram) (pu : Pushes c.p.ram d.p.ram) :
    Thru late.spec V d (late.Ran (fun _ r' => r' 0x0E = 8 → ∃ e, Went n c.p.ram e r') r) :=
  (half_meets hn h b H e8 z z7 w un fun far => clear_of_place f m x.steered.same x.moved x.box sc e8 b1 lo hi far).mono fun _ R =>
    ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), fun k => ⟨_, B, b1, pu, (R.rel k).1, (R.rel k).2⟩⟩

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ [0x0E, 0x70B, 0x747, 0x791, 0x3D0, 0xCE, 0xB5, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x6D, 0x86, 0x400]).all
    fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide
private theorem two_kept : ∀ a ∈ wholeOf 0 ++ wholeOf 1, a ∈ allKept.held := fun _ ha => List.mem_append_left _ ha

theorem aside_by1 (h : Falling.Aside q e) (lo : 256 ≤ placeR q) (hi : placeR q < 16776960) : By1 q e ∧ Pushes q e := by
  obtain ⟨a, b⟩ := aside_wide h lo hi
  refine ⟨⟨a, b.imp id (·.imp id (·.1))⟩, ?_⟩
  unfold Pushes
  rw [px_place, px_place, a]
  rcases b with b | b | ⟨b, v⟩
  · left; omega
  · left; omega
  · exact .inr ⟨v, by omega⟩

/-- **From the collision to the end of the frame**, anywhere. -/
theorem went (hn : n ≤ 5000) (x : Strides r s c) (f : Fit7 r) (m : late.Mem r) (w : Rested r) (H : Herd n n r) (un : Unseen c.p.ram)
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
    refine went_tail hn x f m lo hi h' (fun (y : UInt16 × VS) hy => ?_) (H.same fun a ha => (e a (by simp [ha])).trans (x.held a ha)) (fun a ha => (e a (by simp [ha])).trans (x.base a ha))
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
      exact went_tail hn x f m lo hi h b Hd sr e ((two _ (by simp)).trans x.eight.2) ((fast _ (by decide)).trans x.free)
        (armed_of w ((two _ (by simp)).trans x.stomp) fun k hk g => (Falling.Collided.untouched C).downed hk (x.downed hk g))
        (fun a => absurd (B.kept.1.symm.trans a) zero) (fun a ha => fast a (by revert a; decide)) B b1 pu
    · exact gone (.inl rfl) e
    · exact gone (.inr (.inr rfl)) e
    · exact gone (.inr (.inl rfl)) e

/-! ## `Skips` -/

theorem skip_tail (hn : n ≤ 5000) (h : Here 0xAEF6 0xF9 .top d) (b : Has bodyC d.p.ram) (H : Herd n n d.p.ram) (e8 : d.p.ram 0x0E = 8) (z : d.p.ram 0x70B = 0) (z7 : d.p.ram 0x747 = 0)
    (w : Armed d.p.ram) (S : Skips q d.p.ram) (no : d.p.ram 0x9F ≠ 0xFC ∨ fast q ≤ fast d.p.ram) :
    Thru late.spec V d fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 8 → Skips q c'.p.ram) := by
  refine (half_wide hn hn h b H e8 z z7 w).mono fun c' R => ⟨R.here.pc, fun k => ?_⟩
  have sl : fast q ≤ fast d.p.ram := no.elim (fun a => S.slow.resolve_right a) id
  have st {v : UInt8} (T : Hits.Stomped v d.p.ram c'.p.ram) : Skips q c'.p.ram :=
    ⟨by rw [T.rest _ (by decide)]; exact S.air, fun i hi => (T.rest i (by revert i; decide)).trans (S.high i hi), .inr T.up⟩
  rcases R.rel.2.2 with o | ⟨_, o | e | T | ⟨T, _⟩, _⟩
  · exact absurd k o.ne
  · exact absurd k o.ne
  · exact ⟨by rw [e _ (by decide)]; exact S.air, fun i hi => (e i (by revert i; decide)).trans (S.high i hi), .inl (by
      unfold fast at sl ⊢; rw [e 0x9F (by decide), e 0x433 (by decide)]; exact sl)⟩
  · exact st T
  · exact st T

private def carried : List UInt16 := allKept.held ++ [0x0E, 0x70B, 0x747, 0x791, 0xB5, 0xCE, 0x416, 0x9F, 0x433]
private theorem carried_out : (carried.all fun a => decide (a < 0x800) && !inRanges hillW a) = true := by native_decide
private theorem hit_out : (allKept.held ++ [0x70B, 0x747, 0x791]).all (fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
private theorem all_carried : ∀ a ∈ (0x1D : UInt16) :: carried, a ∈ all := by
  have : ((0x1D : UInt16) :: carried).all (fun a => all.contains a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha

theorem skips (hn : n ≤ 5000) (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (hl : HillsBy 19712 c.p.ram) (F : Free c.p.ram)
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
  · obtain ⟨si, so⟩ := f.site m r8 x.steered.same x.moved p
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

#print axioms went
#print axioms skips
end Smb.Level.Surface.Arcs
