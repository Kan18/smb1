import Smb.Level.Surface.PolePast

/-!
# Nobody passes the pole below its top: the tick

`rover_past`: `rover_tick`, and if he is still under control behind the tick (`$0E` = 8), `Past`: from in front of pixel 3162 (`Ahead`) he is in front of it again, or past it above the screen or at `$CE` < `$15`.

Two premises more than in `rover_tick`, both on the state in front of the tick:
* `whole`: the pole has no empty cell in rows 0 to 9 (from pixel 3153.5 on). `Fit8.map` has rows 8 and 9; the maps that are carried allow 0 in rows 0 to 7.
* `brisk`: he falls through the base block's row in at most 3 frames, or he is slow (`FrontOf.Brisk`). It is asked only while he falls left of pixel 3156, on the screen, and it is not carried here.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall Smb.Level.Surface.FrontOf
open Smb.Level.Surface.Falling (Overhead Soled restRows)

variable {r r' s q e : Ram} {c c' d : Plan.Core} {n : Nat}

private theorem shaft_kept : ∀ a : UInt16, shaft a = true → a ∈ cells ∧ a < 0x800 ∧ inRanges moveRanges a = false := by
  have t : ((List.range 0x800).all fun k => !shaft k.toUInt16 || (cells.contains k.toUInt16 && !inRanges moveRanges k.toUInt16)) = true := by native_decide
  intro a h
  have l : a < 0x800 := by unfold shaft at h; bv_decide
  have k := List.all_eq_true.1 t a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 l))
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, h] at k
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at k
  exact ⟨k.1, l, k.2⟩

/-- The pole stays whole up to the collision. -/
theorem Strides.whole (x : Strides r s c) (fl : Whole r) : Whole c.p.ram := fun a h six => by
  obtain ⟨k1, k2, k3⟩ := shaft_kept a h
  rw [x.moved.same a k2 k3, x.steered.same a k1]; exact fl a h six

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem foe_out : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges hitRanges a = false := by decide

/-- **At the enemies**: he goes on, with `Past`, or he holds the pole. -/
structure AtP (n : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top c
  body : Has bodyC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  herd : Herd n n c.p.ram
  how : (∃ m, Right m c.p.ram ∧ Past r c.p.ram) ∨ c.p.ram 0x0E = 4

/-- **By the pole.** -/
theorem Strides.post_past (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (H : Herd n n r) (V : Rove r) (p : AtPost c.p.ram) (fl : Whole r)
    (br : r 0xB5 = 1 → Brisk (footOf r)) : Thru late.spec [] c (AtP n r) := by
  obtain ⟨si, so⟩ := f.site m r8 x.steered.same x.moved p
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
    obtain ⟨k, g⟩ := f.right m x.steered.same x.moved x.box sc e8 b1 (by omega) (by omega)
    exact .inl ⟨k, g, (x.past f m r8 V p (x.whole fl) br off).alike al⟩
  | pole on held =>
    obtain ⟨u, v, _, ev, k⟩ := held
    exact .inr (by rw [kc _ (by decide), ← ev]; exact k.routine)

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ [0x0E, 0xB5, 0x6D, 0x86, 0x400]).all
    fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- **Above the screen.** -/
theorem Strides.sky_past (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (H : Herd n n r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936) (z : c.p.ram 0xB5 = 0) :
    Thru late.spec V c (AtP n r) := by
  have b := behind_of x.stack x.steer
  have kc : Has skyC c.p.ram := fun d hd => by
    simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, z]
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
  refine (sky_run x.here kc).mono fun d ⟨h', s', _⟩ => ?_
  have e := clear_of s' sky_out
  have eB : d.p.ram 0xB5 = 0 := (e _ (by simp)).trans z
  have b1 : By1 c.p.ram d.p.ram := By1.still fun a ha => e a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp)
  have mo := f.moved m x.steered.same x.moved
  obtain ⟨k, g⟩ := f.right m x.steered.same x.moved x.box (fun a ha => e a (by simp [ha])) ((e _ (by simp)).trans x.eight.1) b1 (by omega) (by omega)
  refine ⟨h', fun (y : UInt16 × VS) hy => ?_, fun a ha => (e a (by simp [ha])).trans (x.base a ha), H.same fun a ha => (e a (by simp [ha])).trans (x.held a ha), .inl ⟨k, g, fun _ _ => ?_⟩⟩
  · rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (List.mem_map_of_mem hy)))))]
    exact b y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))
  · exact ⟨fun _ => ⟨fun one => by rw [eB] at one; exact absurd one (by decide), fun one => by rw [eB] at one; exact absurd one (by decide)⟩, fun _ => .inl eB⟩

/-- **From the enemies to the end of the frame.** -/
theorem AtP.ends (hn : n ≤ 401) (x : AtP n r c) : Thru late.spec V c (late.Ran (fun r r' => r' 0x0E = 8 → Past r r') r) := by
  rcases x.how with ⟨m, g, p⟩ | does
  · refine (Hits.half_path hn hn x.here x.body x.herd g).mono fun c2 P => ⟨P.here, P.flags, P.mem, P.two, fun i hi => (P.same i hi).trans (x.saved i hi), fun e8 => ?_⟩
    rcases P.rel.2.2 with o | ⟨_, k⟩
    · exact absurd e8 o.ne
    · exact p.alike ⟨k _ List.mem_cons_self, fun i hi => k i (List.mem_cons_of_mem _ hi)⟩
  · refine (else_half (by omega) (.inr (.inl rfl)) x.here x.body x.herd does).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), fun e8 => ?_⟩
    rcases R.rel.2 with k | ⟨k | ⟨_, k⟩, _⟩
    · exact absurd e8 k.1.ne
    · rw [k] at e8; exact absurd e8 (by decide)
    · rw [k] at e8; exact absurd e8 (by decide)

/-- **The tick near the pole**, from pixel 3153.5 on. -/
theorem past_near (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (lo : 807296 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 809472) (whole : Whole c.p.ram) (brisk : c.p.ram 0xB5 = 1 → Brisk (footOf c.p.ram)) :
    ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → Past c.p.ram c'.p.ram := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := S.play
  have t := late_tick (R := fun r r' => r' 0x0E = 8 → Past r r') E fun d h' hf e => by
    have two := E.ram.two
    rw [← e] at m f H v e8 z7 z lo hi two whole brisk
    refine (stride_with rest_follows h' hf two m f.toFit7 e8 z z7).bind fun c1 k => ?_
    rcases k with k | ⟨s, x, _⟩
    · refine Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, fun _ A _ => ?_⟩
      have al := (of_all k.1.same).alike
      exact ⟨fun _ => A.alike al, fun q => by rw [place_same al.2] at q; omega⟩
    have wh := f.moved m x.steered.same x.moved
    by_cases zero : c1.p.ram 0xB5 = 0
    · exact Thru.drop ((x.sky_past f m H (by omega) (by omega) zero).bind fun c2 M => M.ends hn)
    have one := (byte_two (f.low m e8 x.steered.same x.moved)).resolve_left zero
    exact (x.post_past f m e8 H v ⟨⟨by omega, by omega⟩, one⟩ whole brisk).bind fun c2 M => Thru.drop (M.ends hn)
  exact fun k c' y => (t.2 k c' y).2.ram.2

/-- **One tick, for a Mario of any size: `rover_tick` with `Past`.** -/
theorem rover_past (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (lo : 770432 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 815232)
    (ways : ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Overhead q ∧ Soled q)
    (whole : 807296 ≤ placeR c.p.ram → Whole c.p.ram) (brisk : 807296 ≤ placeR c.p.ram → c.p.ram 0xB5 = 1 → Brisk (footOf c.p.ram)) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ NextR n c c' ∧ (c'.p.ram 0x0E = 8 → Past c.p.ram c'.p.ram) := by
  have t := rover_tick hn E S f H v lo hi ways
  refine ⟨t.1, fun m c' y => ?_⟩
  obtain ⟨a, b, N⟩ := t.2 m c' y
  refine ⟨a, b, N, fun e8 => ?_⟩
  by_cases far : 809472 ≤ placeR c.p.ram
  · exact fun _ k => by omega
  by_cases near : 807296 ≤ placeR c.p.ram
  · exact past_near hn E S f H v near (by omega) (whole near) (brisk near) m c' y e8
  cases N with
  | paused _ _ same _ =>
    exact past_short (by omega) (by rw [place_same same.alike.2]; omega)
  | goes _ _ _ _ _ high => exact past_short (by omega) high
  | hurt _ o => exact absurd e8 o.ne
  | leaves _ o => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))
  | grabs _ o _ => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))

#print axioms rover_past
end Smb.Level.Surface.Steer
