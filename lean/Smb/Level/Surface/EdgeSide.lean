import Smb.Level.Surface.EdgeRover
import Smb.Level.Surface.SideTick

/-!
# Whoever takes the pole hangs on its left side, also at the screen's edges

`edge_side_tick`: `side_tick` with `FitE` for `Fit8`. `Scrolls` is not asked for: the screen moves only if he is 76 pixels or more from its edge (`FitW.ran`).
-/

/-! ## The numbers of 1-1

Places are in 1/256 pixel. -/

/-- Pixel 3009.5: the goombas are left of him. -/
local notation "begin_" => 770432
/-- Pixel 3136: the first column of the map by the pole. -/
local notation "columns" => 802816
/-- Pixel 3162: the middle of the pole. -/
local notation "mast" => 809472

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon
open Smb.Level.Surface.Wide (Rear scrolls_seen place_gap hc_moved)
open Smb.Level.Surface.Eighth (looks looks_tail)
open Smb.Bound.SpeedLink (HC hc)

variable {r s q : Ram} {k n : Nat} {c : Plan.Core}

/-- **In the collision by the pole he is 16 pixels or more from the screen's edge**: `Rear.face`. -/
theorem _root_.Smb.Level.Surface.Wide.Rear.face_wide (R : Rear r) (f : FitW r) (m : late.Mem r) (z : r 0x70B = 0) (st : Steered r s) (mv : Moved s q) (p : NearPole q) : faceOf q = 1 := by
  have T := f.ran m z st mv
  have a := T.moves; have b := T.shown
  rw [st.same.dist.2.1] at a
  have L : (hc r).L.toNat ≤ 3096 := R
  have p := p.1
  have pl := Wide.place_px q
  have far : 16 ≤ Wide.dist q ∧ Wide.dist q ≤ 239 := by rcases a with a | a <;> omega
  have px : (hc q).P.toNat = Push.px q := px_at q
  have dq : Wide.dist q = (Push.px q : Int) - (hc q).L.toNat := rfl
  have g : (Wide.gap q : Int) = Wide.dist q := by
    have l : (hc q).L ≤ (hc q).P := UInt16.le_iff_toNat_le.2 (by omega)
    show ((((hc q).P - (hc q).L).toNat : Nat) : Int) = _
    rw [UInt16.toNat_sub_of_le _ _ l]
    have := UInt16.le_iff_toNat_le.1 l
    omega
  have low := Wide.gap_low (r := q) (by omega)
  unfold faceOf
  have : ¬ q 0x86 - q 0x71C < 16 := by
    rw [UInt8.lt_iff_toNat_lt, low, show (16 : UInt8).toNat = 16 from rfl]; omega
  simp [this]

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem foe_out : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges hitRanges a = false := by decide

/-- **By the pole.** -/
theorem Strides.edge_post_side (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (H : Herd n n r) (p : AtPost c.p.ram) (one : faceOf c.p.ram = 1) :
    Thru late.spec [] c (AtS n r) := by
  obtain ⟨si, so⟩ := f.site m z x.steered x.moved r8 p
  refine (Thru.drop (the_hit x.here x.stack si so)).bind fun c3 ⟨h3, k3, hit, hm⟩ => (Thru.drop (from_collision_time h3 k3)).mono fun c4 ⟨h4, b, a4, s4, _⟩ => ?_
  have kc (i : UInt16) (hi : i ∈ cells) : c4.p.ram i = c3.p.ram i := a4 i (all_cell hi)
  refine ⟨h4, b, fun i hi => (s4 i hi).trans ((hm i (saved_out i hi).1 (saved_out i hi).2).trans (x.base i hi)), H.same fun i hi => ?_, ?_⟩
  · have k := foe_kept i hi
    rw [a4 i (all_cell (foe_cell k)), hm i (foe_out i k).1 (foe_out i k).2, x.held i hi]
  cases hit with
  | free off cc =>
    have al : Alike (collided c.p.ram) c4.p.ram :=
      ⟨(kc _ (by decide)).trans (cc _ (by decide)), fun i hi => (kc i (by revert i; decide)).trans (cc i (by revert i; decide))⟩
    have e8 : c4.p.ram 0x0E = 8 := by
      rw [kc _ (by decide), cc _ (by decide)]
      exact (collided_other c.p.ram (by decide) (by decide) (by decide)).trans si.engine
    have b1 : By1 c.p.ram c4.p.ram := by
      have b1 := hit_by1 si so
      unfold By1 Push.px at b1 ⊢
      rw [al.2 0x400 (by decide), al.2 0x6D (by decide), al.2 0x86 (by decide)]; exact b1
    have sc : ∀ i ∈ boxed8, c4.p.ram i = c.p.ram i := fun i hi => (a4 i (all_cell (by revert i; decide))).trans
      ((by revert i; decide : ∀ i ∈ boxed8, i < 0x800 ∧ inRanges hitRanges i = false) i hi |> fun o => hm i o.1 o.2)
    have near := p.1
    unfold NearPole at near
    exact .inl (FitW.right f.toFitW m z x.steered x.moved x.box sc e8 b1 (by omega) (by omega))
  | pole on held =>
    obtain ⟨u, v, eu, ev, k⟩ := held
    exact .inr ⟨by rw [kc _ (by decide), ← ev]; exact k.routine, by rw [kc _ (by decide), ← ev, k.facing, eu]; exact one⟩

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ [0x0E, 0x6D, 0x86, 0x400]).all
    fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- **Above the screen.** -/
theorem Strides.edge_sky_side (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (H : Herd n n r) (lo : begin_ ≤ placeR r) (hi : placeR r < 1047936) (zero : c.p.ram 0xB5 = 0) :
    Thru late.spec V c (AtS n r) := by
  have b := behind_of x.stack x.steer
  have kc : Has skyC c.p.ram := fun d hd => by
    simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, zero]
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
  refine (sky_run x.here kc).mono fun d ⟨h', s', _⟩ => ?_
  have e := clear_of s' sky_out
  have b1 : By1 c.p.ram d.p.ram := By1.still fun a ha => e a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp)
  have mo := f.moved m z x.steered x.moved
  refine ⟨h', fun (y : UInt16 × VS) hy => ?_, fun a ha => (e a (by simp [ha])).trans (x.base a ha), H.same fun a ha => (e a (by simp [ha])).trans (x.held a ha),
    .inl (FitW.right f.toFitW m z x.steered x.moved x.box (fun a ha => e a (by simp [ha])) ((e _ (by simp)).trans x.eight.1) b1 (by omega) (by omega))⟩
  rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (List.mem_map_of_mem hy)))))]
  exact b y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))

/-- **Whoever takes the pole from a `Rear` state hangs on its left side** (`$33` = 1: he looks right), at any size, anywhere on the screen, from pixel 3009.5 to 3162. -/
theorem edge_side_tick {c c' : Plan.Core} {k : Nat} (hn : n ≤ 401) (E : Entry late.Between c) (play : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0) (w : Rested c.p.ram)
    (f : FitE c.p.ram) (H : Herd n n c.p.ram) (lo : begin_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < mast) (R : Rear c.p.ram)
    (t : Tick oneOne c k c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) : c'.p.ram 0x33 = 1 := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := play
  refine ((late_tick (R := fun _ r' => Leftward r') E fun d h' hf e => ?_).2 k c' t).2.ram.2 on
  have two := E.ram.two
  rw [← e] at m f H e8 z7 z lo hi w two R
  refine (stride_wide rest_follows h' hf two m f.toFitW e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, _⟩
  · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .of_ne (by rw [k.1.same _ (all_cell (by decide)), e8]; decide)⟩
  have wh := f.moved m z x.steered x.moved
  by_cases p : AtPost c1.p.ram
  · exact (x.edge_post_side f m z e8 H p (R.face_wide f.toFitW m z x.steered x.moved p.1)).bind fun c2 M => Thru.drop (M.ends hn)
  by_cases zero : c1.p.ram 0xB5 = 0
  · exact Thru.drop ((x.edge_sky_side f m z H lo (by omega) zero).bind fun c2 M => M.ends hn)
  have one := (byte_two (f.low_page m x.steered.same e8 x.moved)).resolve_left zero
  have l : placeR c1.p.ram < columns := by
    rcases (by omega : placeR c1.p.ram < columns ∨ columns ≤ placeR c1.p.ram) with l | l
    · exact l
    · exact absurd ⟨⟨l, by omega⟩, one⟩ p
  exact Thru.drop (x.short_side hn w H ⟨by omega, l⟩)

#print axioms edge_side_tick
end Smb.Level.Surface.Steer
