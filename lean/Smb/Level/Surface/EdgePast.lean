import Smb.Level.Surface.EdgeRover
import Smb.Level.Surface.HeldFront
import Smb.Level.Surface.PolePastTick

/-!
# Nobody passes the pole below its top, also at the screen's edges

`edge_rover_past`: `rover_past` with `FitE` for `Fit8`, from pixel 3009.5 to 3162: `edge_rover`, and `Past` if he is still under control. The premises `whole` and `brisk` are those of `rover_past`.
-/

/-! ## The numbers of 1-1

Places are in 1/256 pixel. -/

/-- Pixel 3009.5: the goombas are left of him. -/
local notation "begin_" => 770432
/-- Pixel 3153.5: from here on a frame can take him to the pole. -/
local notation "beside_" => 807296
/-- Pixel 3158: the pole is in his reach. -/
local notation "touch" => 808448
/-- Pixel 3162: the middle of the pole. -/
local notation "mast" => 809472

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall Smb.Level.Surface.FrontOf
open Smb.Level.Surface.Falling (Overhead Soled restRows)

variable {r r' s q e : Ram} {c c' d : Plan.Core} {n : Nat}

/-- **The collision by the pole**, if he does not take hold of it: `Strides.past`. -/
theorem Strides.edge_past (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (V : Rove r) (p : AtPost c.p.ram) (fl : Whole c.p.ram)
    (br : r 0xB5 = 1 → Brisk (footOf r)) (off : ¬ Holds c.p.ram) : Past r (collided c.p.ram) := by
  obtain ⟨si, so⟩ := f.site m z x.steered x.moved r8 p
  have L := hit_lower si so
  have mo := f.moved m z x.steered x.moved
  have near := p.1.1
  have free : touch ≤ placeR c.p.ram → placeR c.p.ram < mast → c.p.ram 0xCE < 0xA5 → c.p.ram 0xCE < 8 := fun a b y => by
    obtain ⟨x1, x2⟩ := px_window si a b
    exact (u8_split _ _).resolve_right fun k => off (holds_at si so fl x1 x2 k y)
  intro A hi
  have high (y2 : c.p.ram 0xCE < 0xA5) (more : mast ≤ placeR c.p.ram → c.p.ram 0xCE < 0x15) :
      (placeR (collided c.p.ram) < mast → Ahead (collided c.p.ram)) ∧ (mast ≤ placeR (collided c.p.ram) → collided c.p.ram 0xB5 = 0 ∨ collided c.p.ram 0xCE < 0x15) := by
    have e := hit_still si so y2 (by
      by_cases k : placeR c.p.ram < mast
      · exact .inr k
      · exact .inl (UInt8.lt_trans (more (by omega)) (by decide)))
    rw [e]
    refine ⟨fun k => ⟨fun _ _ a => u8_le_lt L.2.2 (free (by omega) k y2), fun _ _ low => ?_⟩, fun k => .inr (u8_le_lt L.2.2 (more k))⟩
    refine (u8_absurd (u8_le_lt L.2.2 y2) ?_).elim
    rw [← (cat_ge (collided c.p.ram 0xCE) (collided c.p.ram 0x416)).2.1]; exact low
  by_cases one : s 0xB5 = 1
  · obtain ⟨one', inv, y, hx, tk, ld, _⟩ := x.edge_step f m z r8 V hi p one
    obtain ⟨_, _, mv⟩ := tk.treads
    rcases u8_split (c.p.ram 0xCE) 0xA5 with y2 | y2
    · refine high y2 fun k => ?_
      -- he was above the pole
      rcases u8_split (r 0xCE) 0xA5 with a | a
      · have up := A.over one' a (by omega)
        have : (airOf c.p.ram).p < 0x1500 := fall_little inv.2 ((cat_low _ _).1 up) mv
        exact (cat_low _ _).2 this
      · have := (A.low one').reach_takes (by show 0xA500 ≤ cat _ _; rw [(cat_ge _ _).2.1]; exact a) inv.1.1 tk
        omega
    · have low : 0xA500 ≤ (airOf c.p.ram).p := by show 0xA500 ≤ cat _ _; rw [(cat_ge _ _).2.1]; exact y2
      obtain ⟨F, _, lt⟩ := (A.low one').takes inv.1 inv.2 (br one') hi tk ld near low
      have lt : placeR (collided c.p.ram) < 809216 := lt
      refine ⟨fun _ => ⟨fun _ y3 _ => ?_, fun _ => F⟩, fun k => by omega⟩
      -- the collision does not lift him over `$A5`
      have k : 0xA500 ≤ (footOf (collided c.p.ram)).air.p := by
        rcases u16_split (airOf c.p.ram).p 0xB000 with b | b
        · by_cases w : (airOf c.p.ram).w < 0x8000
          · rw [(ld.sinks low b w).2]; exact low
          · rcases (ld.rises low b (u16_dn w)).2 with k | k
            · rw [k]; exact low
            · rw [k.1]; exact low
        · exact (u16_a8 (ld.floor b).2.1).2
      have k : 0xA500 ≤ cat (collided c.p.ram 0xCE) (collided c.p.ram 0x416) := k
      rw [(cat_ge _ _).2.1] at k
      exact (u8_absurd y3 k).elim
  · have ce := f.first m x.steered.same r8 x.moved one p.2
    exact high (u8_le_lt ce (by decide)) fun _ => u8_le_lt ce (by decide)

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem foe_out : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges hitRanges a = false := by decide

/-- **By the pole.** -/
theorem Strides.edge_post_past (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (H : Herd n n r) (V : Rove r) (p : AtPost c.p.ram) (fl : Whole r)
    (br : r 0xB5 = 1 → Brisk (footOf r)) : Thru late.spec [] c (AtP n r) := by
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
    obtain ⟨k, g⟩ := FitW.right f.toFitW m z x.steered x.moved x.box sc e8 b1 (by omega) (by omega)
    exact .inl ⟨k, g, (x.edge_past f m z r8 V p (x.whole fl) br off).alike al⟩
  | pole on held =>
    obtain ⟨u, v, _, ev, k⟩ := held
    exact .inr (by rw [kc _ (by decide), ← ev]; exact k.routine)

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ [0x0E, 0xB5, 0x6D, 0x86, 0x400]).all
    fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- **Above the screen.** -/
theorem Strides.edge_sky_past (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (H : Herd n n r) (lo : begin_ ≤ placeR r) (hi : placeR r < 1047936) (zero : c.p.ram 0xB5 = 0) :
    Thru late.spec V c (AtP n r) := by
  have b := behind_of x.stack x.steer
  have kc : Has skyC c.p.ram := fun d hd => by
    simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, zero]
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
  refine (sky_run x.here kc).mono fun d ⟨h', s', _⟩ => ?_
  have e := clear_of s' sky_out
  have eB : d.p.ram 0xB5 = 0 := (e _ (by simp)).trans zero
  have b1 : By1 c.p.ram d.p.ram := By1.still fun a ha => e a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp)
  have mo := f.moved m z x.steered x.moved
  obtain ⟨k, g⟩ := FitW.right f.toFitW m z x.steered x.moved x.box (fun a ha => e a (by simp [ha])) ((e _ (by simp)).trans x.eight.1) b1 (by omega) (by omega)
  refine ⟨h', fun (y : UInt16 × VS) hy => ?_, fun a ha => (e a (by simp [ha])).trans (x.base a ha), H.same fun a ha => (e a (by simp [ha])).trans (x.held a ha), .inl ⟨k, g, fun _ _ => ?_⟩⟩
  · rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (List.mem_map_of_mem hy)))))]
    exact b y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))
  · exact ⟨fun _ => ⟨fun one => by rw [eB] at one; exact absurd one (by decide), fun one => by rw [eB] at one; exact absurd one (by decide)⟩, fun _ => .inl eB⟩

/-- **The tick near the pole**, from pixel 3153.5 on. -/
theorem edge_past_near (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitE c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (lo : beside_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < mast) (whole : Whole c.p.ram) (brisk : c.p.ram 0xB5 = 1 → Brisk (footOf c.p.ram)) :
    ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → Past c.p.ram c'.p.ram := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := S.play
  have t := late_tick (R := fun r r' => r' 0x0E = 8 → Past r r') E fun d h' hf e => by
    have two := E.ram.two
    rw [← e] at m f H v e8 z7 z lo hi two whole brisk
    refine (stride_wide rest_follows h' hf two m f.toFitW e8 z z7).bind fun c1 k => ?_
    rcases k with k | ⟨s, x, _⟩
    · refine Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, fun _ A _ => ?_⟩
      have al := (of_all k.1.same).alike
      exact ⟨fun _ => A.alike al, fun q => by rw [place_same al.2] at q; omega⟩
    have wh := f.moved m z x.steered x.moved
    by_cases zero : c1.p.ram 0xB5 = 0
    · exact Thru.drop ((x.edge_sky_past f m z H (by omega) (by omega) zero).bind fun c2 M => M.ends hn)
    have one := (byte_two (f.low_page m x.steered.same e8 x.moved)).resolve_left zero
    exact (x.edge_post_past f m z e8 H v ⟨⟨by omega, by omega⟩, one⟩ whole brisk).bind fun c2 M => Thru.drop (M.ends hn)
  exact fun k c' y => (t.2 k c' y).2.ram.2

/-- Short of pixel 3153.5 nothing is asked. -/
theorem past_rim {e : Ram} (lo : placeR r < beside_) (h : placeR e ≤ placeR r + 640 ∨ Rimmed r e) (f : FitE r) : Past r e := by
  rcases h with h | h
  · exact past_short lo h
  · have a := h.most
    have b : placeR r < 791040 := Int.not_le.1 fun k => by have := f.gap k; have := h.1; omega
    exact fun _ _ => ⟨fun _ => ahead_short (by omega), fun _ => by omega⟩

/-- **One tick, for a Mario of any size, anywhere on the screen: `edge_rover` with `Past`.** -/
theorem edge_rover_past (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitE c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (lo : begin_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < mast)
    (ways : ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Overhead q ∧ Soled q)
    (whole : beside_ ≤ placeR c.p.ram → Whole c.p.ram) (brisk : beside_ ≤ placeR c.p.ram → c.p.ram 0xB5 = 1 → Brisk (footOf c.p.ram)) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ (NextR n c c' ∨ Rims n c c') ∧ (c'.p.ram 0x0E = 8 → Past c.p.ram c'.p.ram) := by
  have t := edge_rover hn E S f H v lo hi ways
  refine ⟨t.1, fun m c' y => ?_⟩
  obtain ⟨a, b, N⟩ := t.2 m c' y
  refine ⟨a, b, N, fun e8 => ?_⟩
  by_cases near : beside_ ≤ placeR c.p.ram
  · exact edge_past_near hn E S f H v near hi (whole near) (brisk near) m c' y e8
  rcases N with N | N
  · cases N with
    | paused _ _ same _ => exact past_rim (by omega) (.inl (by rw [place_same same.alike.2]; omega)) f
    | goes _ _ _ _ _ high => exact past_rim (by omega) (.inl high) f
    | hurt _ o => exact absurd e8 o.ne
    | leaves _ o => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))
    | grabs _ o _ => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))
  · exact past_rim (by omega) (.inr N.rim) f

#print axioms edge_rover_past
end Smb.Level.Surface.Steer
