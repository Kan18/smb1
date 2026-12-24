import Smb.Level.Surface.EdgeComing

/-!
# `rover_comes` for anyone on the screen

`edge_comes`: one tick from pixel 3009.5 to 3162, for a Mario of any size, at any distance from the screen's edges: how it ends (`NextR`, or `Rims` left of pixel 3090), that he does not pass the pole below
its top (`Past`), and `Coming` again if he has jumped; before the tick he may be one who stands and has not jumped yet (`Comer`). `edge_comes_near` is that with the map as `Mapping`.

It asks what `rover_comes` asks, with `FitE` for `Fit8`, and `Shoved`: at 240 pixels from the screen's left edge he stands still (`shoved_step` carries it).
-/

/-! ## The numbers of 1-1

Places are in 1/256 pixel. -/

/-- Pixel 3009.5: the goombas are left of him. -/
local notation "begin_" => 770432
/-- Pixel 3040: the end of the stairs. -/
local notation "stairs" => 778240
/-- Pixel 3136: the first column of the map by the pole. -/
local notation "columns" => 802816
/-- Pixel 3153.5: from here on a frame can take him to the pole. -/
local notation "beside_" => 807296
/-- Pixel 3155: the top of the pole's block. -/
local notation "ledge" => 807680
/-- Pixel 3158: the pole is in his reach. -/
local notation "touch" => 808448
/-- Pixel 3162: the middle of the pole. -/
local notation "mast" => 809472

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall Smb.Level.Surface.FrontOf
open Smb.Level.Surface.Falling (Collided Overhead Soled Airy restRows)

variable {r r' s q e : Ram} {c c' d : Plan.Core} {n : Nat}

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem foe_out : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges hitRanges a = false := by decide
private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ calmed ++ [0xB5, 0x709, 0x70A]).all fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

section
variable (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (H : Herd n n r) (lo : begin_ ≤ placeR r) (hi : placeR r < mast)
include x f m z H lo hi

/-- **The collision has left him alone.** -/
theorem Strides.edge_rests (h : Here 0xAEF6 0xF9 .top d) (b : Has bodyC d.p.ram) (k : ∀ a ∈ calmed, d.p.ram a = c.p.ram a) (g : Comely d.p.ram) : AtC n r d := by
  have mo := f.moved m z x.steered x.moved
  have b1 : By1 c.p.ram d.p.ram := By1.still fun a ha => k a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp [calmed])
  exact ⟨h, b, fun a ha => (k a (by simp [calmed, ha])).trans (x.base a ha), H.same fun a ha => (k a (by simp [calmed, ha])).trans (x.held a ha),
    .inl (let ⟨j, w⟩ := FitW.right f.toFitW m z x.steered x.moved x.box (fun a ha => k a (by simp [calmed, ha])) ((k _ (by simp [calmed])).trans x.eight.1) b1 (by omega) (by omega); ⟨j, w, g⟩)⟩

variable (r8 : r 0x0E = 8)
include r8

/-- **Above the screen.** -/
theorem Strides.edge_sky_comes (zero : c.p.ram 0xB5 = 0) : Thru late.spec Play.V c (AtC n r) := by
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
  have no {P : Prop} (one : d.p.ram 0xB5 = 1) : P := by rw [eB] at one; exact absurd one (by decide)
  refine x.edge_rests f m z H lo hi h' (fun (y : UInt16 × VS) hy => ?_) (fun a ha => e a (by simp [ha])) fun A _ P => coming_of A P (fun one => no one) fun one => no one
  · rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (List.mem_map_of_mem hy)))]
    exact b y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))

variable (K : (c.p.ram 0x709, c.p.ram 0x70A) ∈ FrontOf.pulls → Nears r) (V : Rove r) (S240 : Shoved r)
include K V S240

/-- **In the open.** -/
theorem Strides.edge_open_comes (O : Vacant c.p.ram) (one : c.p.ram 0xB5 = 1) (lo' : stairs ≤ placeR c.p.ram) (hi' : placeR c.p.ram < touch) (y1 : 0x97 ≤ c.p.ram 0xCE)
    (y2 : c.p.ram 0xCE < 0xB0) (by_ : ledge ≤ placeR c.p.ram → c.p.ram 0xCE < 0xA0) : Thru late.spec Play.V c (AtC n r) := by
  have dry : c.p.ram 0x704 = 0 := by
    rw [x.moved.same _ (by decide) (by decide)]; exact (x.steered.same.dry (mem_dry m).1).swim
  refine (open_run x.here x.stack O lo' hi' x.eight.1 one x.falls.state y1 y2 by_ dry).bind fun c3 ⟨h3, k3, st, hm⟩ => (from_collision_time h3 k3).mono fun c4 ⟨h4, b, a4, s4, _⟩ => ?_
  have kc (i : UInt16) (hi : i ∈ cells) (o : i < 0x800 ∧ inRanges openW i = false) : c4.p.ram i = c.p.ram i := (a4 i (all_cell hi)).trans (hm i o.1 o.2)
  refine x.edge_rests f m z H lo hi h4 b (fun a ha => ?_) fun A R P => x.edge_coming_open f m z r8 V K S240 P hi one (fun i hi n1 n2 => ?_) ?_ by_ A R
  · simp only [calmed, List.mem_append] at ha
    rcases ha with ((ha | ha) | ha) | ha
    · have o : a < 0x800 ∧ inRanges openW a = false := by revert a; decide
      exact (s4 a ha).trans (hm a o.1 o.2)
    · have k := foe_kept a ha
      have o : ∀ i ∈ foes, i < 0x800 ∧ inRanges openW i = false := by
        have : (foes.all fun a => decide (a < 0x800) && !inRanges openW a) = true := by native_decide
        intro a ha; simpa using List.all_eq_true.1 this a ha
      exact kc a (foe_cell k) (o a k)
    · exact kc a (by revert a; decide) (by revert a; decide)
    · exact kc a (by revert a; decide) (by revert a; decide)
  · exact kc i (by revert i; decide) (by revert i; decide)
  · rw [a4 _ (all_cell (by decide))]; rcases st with st | st <;> rw [st] <;> decide

omit lo in
/-- **By the pole.** -/
theorem Strides.edge_post_comes (p : AtPost c.p.ram) (A : Ahead r) (at_ : c.p.ram 0xCE < 0x97 ∨ touch ≤ placeR c.p.ram ∨ 0xA0 ≤ c.p.ram 0xCE) : Thru late.spec Play.V c (AtC n r) := by
  obtain ⟨si, so⟩ := f.site m z x.steered x.moved r8 p
  refine (the_hit x.here x.stack si so).bind fun c3 ⟨h3, k3, hit, hm⟩ => (from_collision_time h3 k3).mono fun c4 ⟨h4, b, a4, s4, _⟩ => ?_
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
    exact .inl ⟨k, g, fun B R P => x.edge_coming_post f m z r8 V K S240 P hi p off A at_ al B R⟩
  | pole on held =>
    obtain ⟨u, v, _, ev, k⟩ := held
    exact .inr (.inr (.inl (by rw [kc _ (by decide), ← ev]; exact k.routine)))

/-- **Short of the pole**, where the map says no more than that there is nothing soft over his head and floor below. -/
theorem Strides.edge_hit_comes (w : Rested r) (over : Overhead c.p.ram) (soled : Soled c.p.ram) (p : Short c.p.ram)
    (at_ : placeR c.p.ram < stairs ∨ c.p.ram 0xCE < 0x97 ∨ 0xB0 ≤ c.p.ram 0xCE) (one : c.p.ram 0xB5 = 1) : Thru late.spec Play.V c (AtC n r) := by
  refine (both_foes Falling.run_checked x.here (behind_of x.stack x.steer) over soled x.falls.state).mono fun d ⟨⟨h, b, sv, C⟩, W⟩ => ?_
  refine ⟨h, b, fun i hi => (sv i hi).trans (x.base i hi), C.herd (H.same x.held), ?_⟩
  rcases Collided.mode C x.eight.1 with e | e | e | e
  · have g : ∃ j, Right j d.p.ram := by
      rcases x.edge_walk f m z r8 w V lo (by omega) p C e (W e).1 (W e).2 with g | g
      · cases g with
        | goes _ _ _ _ right _ _ => exact right
        | grabs e' _ => rw [e] at e'; exact absurd e' (by decide)
        | leaves e' => rw [e] at e'; exact absurd e' (by decide)
      · exact g.right
    obtain ⟨j, g⟩ := g
    exact .inl ⟨j, g, fun A R P => x.edge_coming_hit f m z r8 V K S240 P lo hi one C e (W e).1 at_ A R⟩
  · exact .inr (.inl e)
  · exact .inr (.inr (.inr e))
  · exact .inr (.inr (.inl e))
end

/-! ## The tick -/

/-- **Before the tick**: he is `Coming`; or he has not jumped yet (`$70A` = `$28`), and if he stands, where he may. -/
def Comer (r : Ram) : Prop := Coming r ∨ r 0x70A = 0x28 ∧ (r 0x1D = 0 → Nears r)

theorem not_old (o : r 0x70A = 0x28) : (r 0x709, r 0x70A) ∉ pulls := fun k => by
  have := pulls_d k
  rw [o] at this; exact absurd this (by decide)

/-- **`Coming` through one tick**, anywhere on the screen. -/
theorem edge_coming_tick (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitE c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram) (K : Comer c.p.ram)
    (S240 : Shoved c.p.ram) (A : Ahead c.p.ram) (O : Cleared c.p.ram) (lo : begin_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < mast)
    (ways : ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Overhead q ∧ Soled q) :
    ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → Airy c'.p.ram → Rove c'.p.ram → (c'.p.ram 0x709, c'.p.ram 0x70A) ∈ pulls → Coming c'.p.ram := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := S.play
  have t := late_tick (R := fun _ r' => r' 0x0E = 8 → Comely r') E fun d h' hf e => by
    have w := S.quiet
    have two := E.ram.two
    rw [← e] at m f H v e8 z7 z lo hi ways w two K A O S240
    refine (stride_wide openRows_follows h' hf two m f.toFitW e8 z z7).bind fun c1 k => ?_
    rcases k with k | ⟨s, x, kl⟩
    · refine Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, fun _ _ _ P => by
        have al := (of_all k.1.same).alike
        refine K.elim (·.alike al) fun ⟨o, _⟩ => absurd P (not_old ((al.2 0x70A (by decide)).trans o))⟩
    have wh := f.moved m z x.steered x.moved
    replace K : (c1.p.ram 0x709, c1.p.ram 0x70A) ∈ pulls → Nears d.p.ram := fun P => K.elim (·.nears) fun ⟨o, k⟩ => k (Classical.byContradiction fun a => x.edge_old f m e8 a o P)
    suffices g : Thru late.spec Play.V c1 (AtC n d.p.ram) from Thru.drop (g.bind fun c2 M => M.ends hn)
    by_cases zero : c1.p.ram 0xB5 = 0
    · exact x.edge_sky_comes f m z H lo hi e8 zero
    have one := (byte_two (f.low_page m x.steered.same e8 x.moved)).resolve_left zero
    by_cases inn : (stairs ≤ placeR c1.p.ram ∧ placeR c1.p.ram < touch) ∧ (0x97 ≤ c1.p.ram 0xCE ∧ c1.p.ram 0xCE < 0xA0)
    · obtain ⟨⟨a, b⟩, y1, y2⟩ := inn
      exact x.edge_open_comes f m z H lo hi e8 K v S240 (O.vacant f.map kl wh.1 wh.2 a b) one a b y1 (UInt8.lt_trans y2 (by decide)) fun _ => y2
    by_cases p : AtPost c1.p.ram
    · refine x.edge_post_comes f m z H hi e8 K v S240 p A ?_
      have near := p.1.1
      rcases u8_split (c1.p.ram 0xCE) 0x97 with y | y
      · exact .inl y
      rcases u8_split (c1.p.ram 0xCE) 0xA0 with y' | y'
      · exact .inr (.inl (Int.not_lt.1 fun l => inn ⟨⟨by omega, l⟩, y, y'⟩))
      · exact .inr (.inr y')
    have l : placeR c1.p.ram < columns := by
      rcases (by omega : placeR c1.p.ram < columns ∨ columns ≤ placeR c1.p.ram) with l | l
      · exact l
      · exact absurd ⟨⟨l, by omega⟩, one⟩ p
    by_cases low : stairs ≤ placeR c1.p.ram ∧ 0x97 ≤ c1.p.ram 0xCE ∧ c1.p.ram 0xCE < 0xB0
    · exact x.edge_open_comes f m z H lo hi e8 K v S240 (O.vacant f.map kl wh.1 wh.2 low.1 (by omega)) one low.1 (by omega) low.2.1 low.2.2 fun _ => by omega
    obtain ⟨a, b⟩ := ways _ (fun a ha => kl a (List.mem_append_right _ ha)) wh.1 wh.2
    refine x.edge_hit_comes f m z H lo hi e8 K v S240 w a b ⟨by omega, l⟩ ?_ one
    by_cases a : placeR c1.p.ram < stairs
    · exact .inl a
    rcases u8_split (c1.p.ram 0xCE) 0x97 with y | y
    · exact .inr (.inl y)
    rcases u8_split (c1.p.ram 0xCE) 0xB0 with y' | y'
    · exact absurd ⟨by omega, y, y'⟩ low
    · exact .inr (.inr y')
  exact fun k c' y => (t.2 k c' y).2.ram.2

/-- **One tick for a Mario of any size, anywhere on the screen, from pixel 3009.5 to 3162**: `rover_comes` with `FitE` and `Shoved` for `Fit8`. -/
theorem edge_comes (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitE c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram) (K : Comer c.p.ram)
    (S240 : Shoved c.p.ram) (A : Ahead c.p.ram) (O : Cleared c.p.ram) (lo : begin_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < mast)
    (ways : ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Overhead q ∧ Soled q)
    (whole : beside_ ≤ placeR c.p.ram → Whole c.p.ram) (brisk : beside_ ≤ placeR c.p.ram → c.p.ram 0xB5 = 1 → Brisk (footOf c.p.ram)) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ (NextR n c c' ∨ Rims n c c') ∧ (c'.p.ram 0x0E = 8 → Past c.p.ram c'.p.ram ∧ ((c'.p.ram 0x709, c'.p.ram 0x70A) ∈ pulls → Coming c'.p.ram)) := by
  have t := edge_rover_past hn E S f H v lo hi ways whole brisk
  have u := edge_coming_tick hn E S f H v K S240 A O lo hi ways
  refine ⟨t.1, fun m c' y => ?_⟩
  obtain ⟨a, b, N, p⟩ := t.2 m c' y
  refine ⟨a, b, N, fun e8 => ⟨p e8, ?_⟩⟩
  rcases N with N | N
  · cases N with
    | paused so ro _ _ => exact u m c' y e8 so.aloft.toAiry ro
    | goes so ro _ _ _ _ => exact u m c' y e8 so.aloft.toAiry ro
    | hurt _ o => exact absurd e8 o.ne
    | leaves _ o => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))
    | grabs _ o _ => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))
  · exact u m c' y e8 N.sound.aloft.toAiry N.rove

/-- **`edge_comes` with the map as it is carried** (`Mapping`). -/
theorem edge_comes_near (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitE c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram) (K : Comer c.p.ram)
    (S240 : Shoved c.p.ram) (A : Ahead c.p.ram) (O : Cleared c.p.ram) (M : Mapping c.p.ram) (lo : begin_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < mast)
    (whole : beside_ ≤ placeR c.p.ram → Whole c.p.ram) (brisk : beside_ ≤ placeR c.p.ram → c.p.ram 0xB5 = 1 → Brisk (footOf c.p.ram)) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ (NextR n c c' ∨ Rims n c c') ∧ (c'.p.ram 0x0E = 8 → Past c.p.ram c'.p.ram ∧ ((c'.p.ram 0x709, c'.p.ram 0x70A) ∈ pulls → Coming c'.p.ram)) :=
  edge_comes hn E S f H v K S240 A O lo hi (edge_ways f M lo hi) whole brisk

#print axioms edge_coming_tick
#print axioms edge_comes
#print axioms edge_comes_near
end Smb.Level.Surface.Steer
