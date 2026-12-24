import Smb.Level.Surface.LagOpen
import Smb.Level.Surface.LagPost
import Smb.Level.Surface.EdgeArc
import Smb.Level.Surface.FreshKeep

/-!
# Where a wall can have pushed him, from pixel 3009.5 on

`walls_tick`: a tick from normal control into normal control, for a Mario of any size. If it is not paused, he is left of pixel 3041 behind it, or he is where his routine (`Moved`, from a state `s` with the cells of `r`)
has taken him, but for the pushes of the pole's own block (`Walled`). The state behind the routine is known by `$45`, `$700` and `$400` too: they are the same at the end of the frame.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Steer Smb.Level.Fall Smb.Level.Surface.Soon Smb.Level.Surface.Skies
open Smb.Level.Surface.Falling (Collided Downed)
set_option maxRecDepth 12000

variable {n : Nat} {r s q e r' : Ram} {c c' d : Plan.Core}

def marks : List UInt16 := [0x45, 0x700, 0x400]
/-- What the end of a frame says of the state `q` in front of the collision. -/
def Tells (q r' : Ram) : Prop := placeR r' < 778496 ∨ Walled q r' ∧ ∀ i ∈ marks, r' i = q i

theorem Tells.drift (h : Tells q e) (D : Drift e r') : Tells q r' := by
  have p : placeR r' = placeR e := place_drift D
  have k (i : UInt16) (hi : i ∈ marks) : r' i = e i := D.own i (by revert i; decide)
  unfold Tells Walled at *
  rw [p, k 0x45 (by decide)]
  exact h.imp id fun ⟨a, b⟩ => ⟨a, fun i hi => (k i hi).trans (b i hi)⟩
theorem Tells.same (p : ∀ i ∈ ([0x6D, 0x86, 0x400, 0x45, 0x700] : List UInt16), e i = q i) : Tells q e :=
  .inr ⟨.inl (by unfold placeR; rw [p 0x6D (by decide), p 0x86 (by decide), p 0x400 (by decide)]), fun i hi => p i (by revert i; decide)⟩

private theorem two_kept : ∀ a ∈ wholeOf 0 ++ wholeOf 1, a ∈ allKept.held := fun _ ha => List.mem_append_left _ ha
private def needed : List UInt16 := allKept.held ++ [0x70B, 0x747, 0x791, 0xB5] ++ boxed8
private theorem needed_all : ∀ a ∈ needed ++ [0x0E, 0x6D, 0x86, 0x400, 0x45, 0x700], a ∈ all := by
  have : (needed ++ [0x0E, 0x6D, 0x86, 0x400, 0x45, 0x700]).all (fun a => all.contains a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem needed_floor : (needed ++ [0x0E, 0x6D, 0x86, 0x400, 0x45, 0x700]).all (fun a => decide (a < 0x800) && !inRanges floorW a) = true := by native_decide
private theorem needed_hit : needed.all (fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ needed ++ [0x0E, 0x6D, 0x86, 0x400, 0x45, 0x700, 0xCE, 0x3D0]).all
    fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- From the enemies to the end, if the collision has left the cells `needed` alone. -/
theorem tells_tail (hn : n ≤ 5000) (x : Strides r s c)
    (cl : ∀ {e : Ram}, (∀ a ∈ boxed8, e a = c.p.ram a) → e 0x0E = 8 → By1 c.p.ram e → 5612 + n ≤ 2 * Push.px e → ∃ m, Clear n m e) (w : Rested r) (H : Herd n n r)
    (h : Here 0xAEF6 0xF9 .top d) (b : Has bodyC d.p.ram) (sr : ∀ i ∈ saved, d.p.ram i = r i) (k : ∀ a ∈ needed, d.p.ram a = c.p.ram a) (e8 : d.p.ram 0x0E = 8) (un : Unseen d.p.ram)
    (b1 : By1 c.p.ram d.p.ram) (T : Tells c.p.ram d.p.ram) : Thru late.spec V d (late.Ran (fun _ r' => r' 0x0E = 8 → Tells c.p.ram r') r) := by
  have ek (i : UInt16) (hi : i ∈ allKept.held) : d.p.ram i = r i := (k i (by simp [needed, hi])).trans (x.held i hi)
  refine (half_meets hn h b (H.same ek) e8 ((k _ (by simp [needed])).trans x.eight.2) ((k _ (by simp [needed])).trans x.free)
    (armed_of w ((k _ (by simp [needed])).trans x.stomp) fun j hk g => Falling.Untouched.downed hk (fun a ha => ek a (two_kept a ha)) g) un
    fun far => cl (fun a ha => k a (by simp [needed, ha])) e8 b1 far).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), fun k => T.drift (R.rel k).2⟩

/-- **From the collision to the end of the frame.** -/
theorem tells_by (hn : n ≤ 5000) (x : Strides r s c)
    (cl : ∀ {e : Ram}, (∀ a ∈ boxed8, e a = c.p.ram a) → e 0x0E = 8 → By1 c.p.ram e → 5612 + n ≤ 2 * Push.px e → ∃ m, Clear n m e) (m : late.Mem r) (w : Rested r) (H : Herd n n r) (un : Unseen c.p.ram)
    (page : c.p.ram 0xB5 ≤ 1) (lo : 256 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 3165 * 256) (site : AtPost c.p.ram → Site c.p.ram ∧ Soft4 c.p.ram) (soft : c.p.ram 0xB5 = 1 → Soft4 c.p.ram)
    (E : 778240 ≤ placeR c.p.ram → placeR c.p.ram < 802816 → Empty c.p.ram) : Thru late.spec V c (late.Ran (fun _ r' => r' 0x0E = 8 → Tells c.p.ram r') r) := by
  have bh := behind_of x.stack x.steer
  have dry : c.p.ram 0x704 = 0 := (x.moved.same _ (by decide) (by decide)).trans (x.steered.same.dry (mem_dry m).1).swim
  have gone {d : Plan.Core} {u : UInt8} (hu : u = 3 ∨ u = 4 ∨ u = 6) (h : Here 0xAEF6 0xF9 .top d) (b : Has bodyC d.p.ram) (sr : ∀ i ∈ saved, d.p.ram i = r i) (Hd : Herd n n d.p.ram)
      (e : d.p.ram 0x0E = u) : Thru late.spec V d (late.Ran (fun _ r' => r' 0x0E = 8 → Tells c.p.ram r') r) := by
    refine (else_half hn hu h b Hd e).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), fun k => ?_⟩
    obtain ⟨_, o | ⟨o | ⟨_, o⟩, _⟩⟩ := R.rel
    · exact absurd k o.1.ne
    · rw [k] at o; subst o; exact absurd hu (by decide)
    · rw [k] at o; exact absurd o (by decide)
  by_cases zero : c.p.ram 0xB5 = 0
  · -- above the screen
    have kc : Has skyC c.p.ram := fun d hd => by
      simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [VS.mem, zero]
      · exact bh _ (by simp [Falling.behindC, Falling.homeC])
      · exact bh _ (by simp [Falling.behindC, Falling.homeC])
    refine (sky_run x.here kc).bind fun d ⟨h', s', _⟩ => ?_
    have e := clear_of s' sky_out
    refine tells_tail hn x cl w H h' (fun (y : UInt16 × VS) hy => ?_) (fun a ha => (e a (by simp [ha])).trans (x.base a ha)) (fun a ha => e a (by simp [ha])) ((e _ (by simp)).trans x.eight.1)
      (fun a b => by rw [e _ (by simp [needed])] at a; rw [e _ (by simp)] at b ⊢; exact un a b) (.still fun a ha => e a (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp))
      (.same fun i hi => e i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp))
    rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (List.mem_map_of_mem hy))))]
    exact bh y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))
  have one : c.p.ram 0xB5 = 1 := byte_two page |>.resolve_left zero
  have seen {d : Ram} (e : d 0xB5 = c.p.ram 0xB5) : Unseen d := fun a => absurd (e.symm.trans a) zero
  by_cases far : placeR c.p.ram < 778240
  · -- left of the stairs' end: any collision
    refine (Falling.collide_run Falling.run_checked x.here bh).bind fun d ⟨h, b, sv, C⟩ => ?_
    have sr (i : UInt16) (hi : i ∈ saved) : d.p.ram i = r i := (sv i hi).trans (x.base i hi)
    have Hd := C.herd (H.same x.held)
    rcases Collided.mode C x.eight.1 with e | e | e | e
    · have two := Collided.two C e
      have fast := Collided.fast C e
      have B := collided_bends C e
      obtain ⟨b1, pu⟩ := aside_by1 (Collided.beside C e).2 lo (by omega)
      have T : Tells c.p.ram d.p.ram := .inl (by have := pu.most; omega)
      refine (half_meets hn h b Hd e ((two _ (by simp)).trans x.eight.2) ((fast _ (by decide)).trans x.free)
        (armed_of w ((two _ (by simp)).trans x.stomp) fun k hk g => (Falling.Collided.untouched C).downed hk (x.downed hk g)) (seen B.kept.1)
        fun far => cl (fun a ha => fast a (by revert a; decide)) e b1 far).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), fun k => T.drift (R.rel k).2⟩
    · exact gone (.inl rfl) h b sr Hd e
    · exact gone (.inr (.inr rfl)) h b sr Hd e
    · exact gone (.inr (.inl rfl)) h b sr Hd e
  by_cases p : AtPost c.p.ram
  · -- by the pole
    obtain ⟨si, so⟩ := site p
    refine (the_hit x.here x.stack si so).bind fun c3 ⟨h3, k3, hit, hm⟩ => (from_collision_time h3 k3).bind fun c4 ⟨h4, b, a4, s4, _⟩ => ?_
    have o := clear_of hm needed_hit
    have k (i : UInt16) (hi : i ∈ needed) : c4.p.ram i = c.p.ram i := (a4 i (needed_all i (List.mem_append_left _ hi))).trans (o i hi)
    have sr (i : UInt16) (hi : i ∈ saved) : c4.p.ram i = r i :=
      (s4 i hi).trans ((hm i ((by decide : ∀ a ∈ saved, a < 0x800 ∧ inRanges hitRanges a = false) i hi).1 ((by decide : ∀ a ∈ saved, a < 0x800 ∧ inRanges hitRanges a = false) i hi).2).trans (x.base i hi))
    cases hit with
    | free off cc =>
      have e (i : UInt16) (hi : i ∈ ([0x0E, 0x6D, 0x86, 0x400, 0x45, 0x700] : List UInt16)) : c4.p.ram i = collided c.p.ram i :=
        (a4 i (needed_all i (List.mem_append_right _ hi))).trans (cc i (by revert i; decide))
      have e8 : c4.p.ram 0x0E = 8 := (e _ (by decide)).trans ((collided_other c.p.ram (by decide) (by decide) (by decide)).trans x.eight.1)
      obtain ⟨W, mk⟩ := post_place si so hi
      have pp : placeR c4.p.ram = placeR (collided c.p.ram) := by unfold placeR; rw [e 0x6D (by decide), e 0x86 (by decide), e 0x400 (by decide)]
      have b1 : By1 c.p.ram c4.p.ram := by
        have b1 := hit_by1 si so
        unfold By1 Push.px at b1 ⊢
        rw [e 0x400 (by decide), e 0x6D (by decide), e 0x86 (by decide)]; exact b1
      refine tells_tail hn x cl w H h4 b sr k e8 (seen (k _ (by simp [needed]))) b1 (.inr ⟨?_, fun i hi => (e i (by revert i; decide)).trans (mk i hi)⟩)
      unfold Walled at W ⊢; rw [pp, e 0x45 (by decide)]; exact W
    | pole on held =>
      obtain ⟨u, v, _, ev, kk⟩ := held
      have e4 : c4.p.ram 0x0E = 4 := (a4 _ (needed_all _ (by simp))).trans (by rw [← ev]; exact kk.routine)
      exact gone (.inr (.inl rfl)) h4 b sr (H.same fun i hi => (k i (by simp [needed, hi])).trans (x.held i hi)) e4
  -- between them
  have l : placeR c.p.ram < 802816 := Int.not_le.1 fun l => p ⟨⟨l, by omega⟩, one⟩
  refine (open_still x.here x.stack (E (by omega) l) ⟨x.eight.1, one, x.falls.state, dry⟩ (soft one).1 (by omega) l).bind fun c3 ⟨h3, k3, hm⟩ => (from_collision_time h3 k3).bind fun c4 ⟨h4, b, a4, s4, _⟩ => ?_
  have o := clear_of hm needed_floor
  have k (i : UInt16) (hi : i ∈ needed ++ [0x0E, 0x6D, 0x86, 0x400, 0x45, 0x700]) : c4.p.ram i = c.p.ram i := (a4 i (needed_all i hi)).trans (o i hi)
  exact tells_tail hn x cl w H h4 b
    (fun i hi => (s4 i hi).trans ((hm i ((by decide : ∀ a ∈ saved, a < 0x800 ∧ inRanges floorW a = false) i hi).1 ((by decide : ∀ a ∈ saved, a < 0x800 ∧ inRanges floorW a = false) i hi).2).trans (x.base i hi)))
    (fun i hi => k i (List.mem_append_left _ hi)) ((k _ (by simp)).trans x.eight.1) (seen (k _ (by simp [needed]))) (.still fun a ha => k a (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp))
    (.same fun i hi => k i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp))

/-- **How a tick ends that was not paused**: `s` is the state in front of his routine, `q` the one behind it. -/
def Went1 (r r' : Ram) : Prop := placeR r' < 778496 ∨ ∃ s q, Steered r s ∧ Steer.Moved s q ∧ Walled q r' ∧ ∀ i ∈ marks, r' i = q i

theorem walls_tick (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitE c.p.ram) (H : Herd n n c.p.ram) (hl : Hills c.p.ram) (O : Cleared c.p.ram)
    (lo : 770432 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 809472)
    (ways : ∀ q : Ram, (∀ a ∈ Falling.restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Falling.Overhead q ∧ Falling.Soled q) :
    ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → (∀ a ∈ all, c'.p.ram a = c.p.ram a) ∨ Went1 c.p.ram c'.p.ram := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := S.play
  have t := late_tick (R := fun r r' => r' 0x0E = 8 → (∀ a ∈ all, r' a = r a) ∨ Went1 r r') E fun d h' hf e => by
    have w := S.quiet
    have two := E.ram.two
    rw [← e] at m f H e8 z7 z lo hi ways w two O hl
    refine (stride_unseen wide_follows h' hf two m f.toFitW e8 z z7).bind fun c1 k => ?_
    rcases k with k | ⟨s, x, kl, un⟩
    · exact Thru.here k.here.bad (k.mem.quiet late_limits) ⟨k.here, k.flags, k.mem, k.two, k.saved, fun _ => .inl k.same⟩
    have mo := f.moved m z x.steered x.moved
    refine Thru.drop ((tells_by hn x (fun sc e8 b far => clear_wide f.toFitW m z x.steered x.moved x.box sc e8 b (by omega) (by omega) far) m w H un (f.low_page m x.steered.same e8 x.moved)
      (by omega) (by omega) (f.site m z x.steered x.moved e8) (fun one => f.soft m x.steered x.moved e8 one) fun a b => ?_).mono fun c' R =>
        ⟨R.here, R.flags, R.mem, R.two, R.same, fun k => .inr ((R.rel k).imp id fun ⟨a, b⟩ => ⟨s, c1.p.ram, x.steered, x.moved, a, b⟩)⟩)
    exact ⟨HillsBy.moved hl (fun a ha => kl a (List.mem_append_left _ ha)) mo.1 mo.2, O.vacant f.map (fun a ha => kl a (List.mem_append_right _ ha)) mo.1 mo.2 a (by omega),
      (ways _ (fun a ha => kl a (List.mem_append_right _ (List.mem_append_right _ ha))) mo.1 mo.2).2⟩
  exact fun k c' y => (t.2 k c' y).2.ram.2

#print axioms walls_tick
end Smb.Level.Surface.Arcs
