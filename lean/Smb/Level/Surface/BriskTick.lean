import Smb.Level.Surface.BriskComes
import Smb.Level.Surface.OpenAir
import Smb.Level.Surface.OpenKeep

/-!
# `Comes` through one tick, for a Mario of any size

`rover_comes`: `rover_past` from pixel 3009.5 to 3162 with `Coming` in the place of its premise `brisk`, and `Coming` again behind the tick if he is still under control.

Premises on the state in front of the tick, besides those of `rover_tick`:
* `Cleared`: the rows 7 to 10 are empty between the stairs and the pole's block (columns 190 to 197). The rows 8 and 9 of the pole are in `Fit8.map`.
* `Ahead`: he is not past the pole below its top (carried by `Past`). For `Past` itself also `Whole`, as in `rover_past`.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall Smb.Level.Surface.FrontOf
open Smb.Level.Surface.Falling (Collided Overhead Soled Airy restRows)

variable {r r' s q e : Ram} {c c' d : Plan.Core} {n : Nat}

/-! ## The map -/

/-- **Nothing between the stairs and the pole's block**, in the rows 7 to 10 and the columns that he can touch behind his movement. -/
structure Cleared (r : Ram) : Prop where
  left : 777600 ≤ placeR r → placeR r < 787072 → ∀ a ∈ openLeft, r a = 0
  right : 785792 ≤ placeR r → placeR r < 809088 → ∀ a ∈ openRight, r a = 0

private theorem open_in : (∀ a ∈ openLeft, a ∈ openRows) ∧ (∀ a ∈ openRight, a ∈ openRows) ∧ (∀ d ∈ openPole, d.1 ∈ openRows) := by decide

theorem Cleared.vacant (O : Cleared r) (g : 802176 ≤ placeR r → Ground r) (k : ∀ a ∈ openRows, q a = r a) (lo : placeR r ≤ placeR q + 640) (hi : placeR q ≤ placeR r + 640)
    (a : 778240 ≤ placeR q) (b : placeR q < 808448) : Vacant q := by
  refine ⟨fun h c hc => ?_, fun h h' c hc => ?_, fun h d hd => ?_⟩
  · rw [k c (open_in.1 c hc)]; exact O.left (by omega) (by omega) c hc
  · rw [k c (open_in.2.1 c hc)]; exact O.right (by omega) (by omega) c hc
  · rw [k _ (open_in.2.2 d hd)]
    have G := g (by omega)
    have z : r 0x575 = 0 := O.right (by omega) (by omega) _ (by decide)
    simp only [openPole, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, z]
    · simp [VS.mem, G.low 0x585 (by decide), show poleMap 0x585 = 0 from by decide]
    · simp [VS.mem, G.low 0x595 (by decide), show poleMap 0x595 = 0 from by decide]
    · simpa [VS.mem, Bare] using G.high 0x576 (by decide)
    · simp [VS.mem, G.low 0x586 (by decide), show poleMap 0x586 = 0x25 from by decide]
    · simp [VS.mem, G.low 0x596 (by decide), show poleMap 0x596 = 0x25 from by decide]

/-! ## From the collision to the enemies -/

/-- What is said of the state at the end of the frame. -/
def Comely (r' : Ram) : Prop := Airy r' → Rove r' → (r' 0x709, r' 0x70A) ∈ FrontOf.pulls → Coming r'

theorem Comely.alike (h : Comely e) (al : Alike e r') : Comely r' := fun A R P => by
  have back : Alike r' e := ⟨al.1.symm, fun i hi => (al.2 i hi).symm⟩
  exact (h (A.keeps (fun i hi => (al.2 i (by revert i; decide)).symm) (.inl (al.2 _ (by decide)).symm)) (R.alike back) (by rw [← al.2 0x709 (by decide), ← al.2 0x70A (by decide)]; exact P)).alike al

/-- **At the enemies**: he goes on, or he holds the pole, or he is in a pipe or a hole. -/
structure AtC (n : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top c
  body : Has bodyC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  herd : Herd n n c.p.ram
  how : (∃ m, Right m c.p.ram ∧ Comely c.p.ram) ∨ c.p.ram 0x0E = 3 ∨ c.p.ram 0x0E = 4 ∨ c.p.ram 0x0E = 6

/-- **From the enemies to the end of the frame.** -/
theorem AtC.ends (hn : n ≤ 401) (x : AtC n r c) : Thru late.spec V c (late.Ran (fun _ r' => r' 0x0E = 8 → Comely r') r) := by
  rcases x.how with ⟨m, g, p⟩ | does
  · refine (Hits.half_path hn hn x.here x.body x.herd g).mono fun c2 P => ⟨P.here, P.flags, P.mem, P.two, fun i hi => (P.same i hi).trans (x.saved i hi), fun e8 => ?_⟩
    rcases P.rel.2.2 with o | ⟨_, k⟩
    · exact absurd e8 o.ne
    · exact p.alike ⟨k _ List.mem_cons_self, fun i hi => k i (List.mem_cons_of_mem _ hi)⟩
  · refine (else_half (by omega) does x.here x.body x.herd rfl).mono fun c2 R =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), fun e8 => ?_⟩
    rcases R.rel.2 with k | ⟨k | ⟨_, k⟩, _⟩
    · exact absurd e8 k.1.ne
    · rw [k] at e8; rw [e8] at does; exact absurd does (by decide)
    · rw [k] at e8; exact absurd e8 (by decide)

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem foe_out : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges hitRanges a = false := by decide

/-- What `AtC` reads of a state in which the collision has done nothing. -/
def calmed : List UInt16 := saved ++ allKept.held ++ boxed8 ++ [0x0E, 0x6D, 0x86, 0x400]

/-- **The collision has left him alone.** -/
theorem Strides.rests (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (H : Herd n n r) (lo : 770432 ≤ placeR r) (hi : placeR r < 809472) (h : Here 0xAEF6 0xF9 .top d)
    (b : Has bodyC d.p.ram) (k : ∀ a ∈ calmed, d.p.ram a = c.p.ram a) (g : Comely d.p.ram) : AtC n r d := by
  have mo := f.moved m x.steered.same x.moved
  have b1 : By1 c.p.ram d.p.ram := By1.still fun a ha => k a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp [calmed])
  exact ⟨h, b, fun a ha => (k a (by simp [calmed, ha])).trans (x.base a ha), H.same fun a ha => (k a (by simp [calmed, ha])).trans (x.held a ha),
    .inl (let ⟨j, w⟩ := f.right m x.steered.same x.moved x.box (fun a ha => k a (by simp [calmed, ha])) ((k _ (by simp [calmed])).trans x.eight.1) b1 (by omega) (by omega); ⟨j, w, g⟩)⟩

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ calmed ++ [0xB5, 0x709, 0x70A]).all fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

section
variable (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (H : Herd n n r) (V : Rove r) (K : Coming r) (lo : 770432 ≤ placeR r) (hi : placeR r < 809472)
include x f m r8 H V K lo hi

omit V in
/-- **Above the screen.** -/
theorem Strides.sky_comes (z : c.p.ram 0xB5 = 0) : Thru late.spec Play.V c (AtC n r) := by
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
  have no {P : Prop} (one : d.p.ram 0xB5 = 1) : P := by rw [eB] at one; exact absurd one (by decide)
  refine x.rests f m H lo hi h' (fun (y : UInt16 × VS) hy => ?_) (fun a ha => e a (by simp [ha])) fun A _ _ => coming_of A ?_ (fun one => no one) fun one => no one
  · rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (List.mem_map_of_mem hy)))]
    exact b y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))
  · rw [e 0x709 (by simp), e 0x70A (by simp)]; exact x.pull f m r8 K

/-- **In the open.** -/
theorem Strides.open_comes (O : Vacant c.p.ram) (one : c.p.ram 0xB5 = 1) (lo' : 778240 ≤ placeR c.p.ram) (hi' : placeR c.p.ram < 808448) (y1 : 0x97 ≤ c.p.ram 0xCE)
    (y2 : c.p.ram 0xCE < 0xB0) (by_ : 807680 ≤ placeR c.p.ram → c.p.ram 0xCE < 0xA0) : Thru late.spec Play.V c (AtC n r) := by
  have dry : c.p.ram 0x704 = 0 := by
    rw [x.moved.same _ (by decide) (by decide)]; exact (x.steered.same.dry (mem_dry m).1).swim
  refine (open_run x.here x.stack O lo' hi' x.eight.1 one x.falls.state y1 y2 by_ dry).bind fun c3 ⟨h3, k3, st, hm⟩ => (from_collision_time h3 k3).mono fun c4 ⟨h4, b, a4, s4, _⟩ => ?_
  have kc (i : UInt16) (hi : i ∈ cells) (o : i < 0x800 ∧ inRanges openW i = false) : c4.p.ram i = c.p.ram i := (a4 i (all_cell hi)).trans (hm i o.1 o.2)
  refine x.rests f m H lo hi h4 b (fun a ha => ?_) fun A R _ => x.coming_open f m r8 V K hi one (fun i hi n1 n2 => ?_) ?_ by_ A R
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

/-- **By the pole.** -/
theorem Strides.post_comes (p : AtPost c.p.ram) (A : Ahead r) (at_ : c.p.ram 0xCE < 0x97 ∨ 808448 ≤ placeR c.p.ram ∨ 0xA0 ≤ c.p.ram 0xCE) : Thru late.spec Play.V c (AtC n r) := by
  obtain ⟨si, so⟩ := f.site m r8 x.steered.same x.moved p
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
    obtain ⟨k, g⟩ := f.right m x.steered.same x.moved x.box sc e8 b1 (by omega) (by omega)
    exact .inl ⟨k, g, fun B R _ => x.coming_post f m r8 V K hi p off A at_ al B R⟩
  | pole on held =>
    obtain ⟨u, v, _, ev, k⟩ := held
    exact .inr (.inr (.inl (by rw [kc _ (by decide), ← ev]; exact k.routine)))

/-- **Short of the pole**, where the map says no more than that there is nothing soft over his head and floor below. -/
theorem Strides.hit_comes (w : Rested r) (over : Overhead c.p.ram) (soled : Soled c.p.ram) (p : Short c.p.ram)
    (at_ : placeR c.p.ram < 778240 ∨ c.p.ram 0xCE < 0x97 ∨ 0xB0 ≤ c.p.ram 0xCE) (one : c.p.ram 0xB5 = 1) : Thru late.spec Play.V c (AtC n r) := by
  refine (both_foes Falling.run_checked x.here (behind_of x.stack x.steer) over soled x.falls.state).mono fun d ⟨⟨h, b, sv, C⟩, W⟩ => ?_
  refine ⟨h, b, fun i hi => (sv i hi).trans (x.base i hi), C.herd (H.same x.held), ?_⟩
  rcases Collided.mode C x.eight.1 with e | e | e | e
  · cases x.walk f m r8 w V lo (by omega) p C e (W e).1 (W e).2 with
    | goes _ _ _ _ right _ _ =>
      obtain ⟨j, g⟩ := right
      exact .inl ⟨j, g, fun A R _ => x.coming_hit f m r8 V K lo hi one C e (W e).1 at_ A R⟩
    | grabs e' _ => rw [e] at e'; exact absurd e' (by decide)
    | leaves e' => rw [e] at e'; exact absurd e' (by decide)
  · exact .inr (.inl e)
  · exact .inr (.inr (.inr e))
  · exact .inr (.inr (.inl e))
end

/-! ## The tick -/

/-- **`Coming` through one tick.** -/
theorem coming_tick (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram) (K : Coming c.p.ram)
    (A : Ahead c.p.ram) (O : Cleared c.p.ram) (lo : 770432 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 809472)
    (ways : ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Overhead q ∧ Soled q) :
    ∀ m c', Tick oneOne c m c' → c'.p.ram 0x0E = 8 → Airy c'.p.ram → Rove c'.p.ram → (c'.p.ram 0x709, c'.p.ram 0x70A) ∈ FrontOf.pulls → Coming c'.p.ram := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := S.play
  have t := late_tick (R := fun _ r' => r' 0x0E = 8 → Comely r') E fun d h' hf e => by
    have w := S.quiet
    have two := E.ram.two
    rw [← e] at m f H v e8 z7 z lo hi ways w two K A O
    refine (stride_with openRows_follows h' hf two m f.toFit7 e8 z z7).bind fun c1 k => ?_
    rcases k with k | ⟨s, x, kl⟩
    · refine Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, fun _ _ _ _ => K.alike (of_all k.1.same).alike⟩
    have wh := f.moved m x.steered.same x.moved
    suffices g : Thru late.spec Play.V c1 (AtC n d.p.ram) from Thru.drop (g.bind fun c2 M => M.ends hn)
    by_cases zero : c1.p.ram 0xB5 = 0
    · exact x.sky_comes f m e8 H K lo hi zero
    have one := (byte_two (f.low m e8 x.steered.same x.moved)).resolve_left zero
    by_cases inn : (778240 ≤ placeR c1.p.ram ∧ placeR c1.p.ram < 808448) ∧ (0x97 ≤ c1.p.ram 0xCE ∧ c1.p.ram 0xCE < 0xA0)
    · obtain ⟨⟨a, b⟩, y1, y2⟩ := inn
      exact x.open_comes f m e8 H v K lo hi (O.vacant f.map kl wh.1 wh.2 a b) one a b y1 (UInt8.lt_trans y2 (by decide)) fun _ => y2
    by_cases p : AtPost c1.p.ram
    · refine x.post_comes f m e8 H v K lo hi p A ?_
      have near := p.1.1
      rcases u8_split (c1.p.ram 0xCE) 0x97 with y | y
      · exact .inl y
      rcases u8_split (c1.p.ram 0xCE) 0xA0 with y' | y'
      · exact .inr (.inl (Int.not_lt.1 fun l => inn ⟨⟨by omega, l⟩, y, y'⟩))
      · exact .inr (.inr y')
    have l : placeR c1.p.ram < 802816 := by
      rcases (by omega : placeR c1.p.ram < 802816 ∨ 802816 ≤ placeR c1.p.ram) with l | l
      · exact l
      · exact absurd ⟨⟨l, by omega⟩, one⟩ p
    by_cases low : 778240 ≤ placeR c1.p.ram ∧ 0x97 ≤ c1.p.ram 0xCE ∧ c1.p.ram 0xCE < 0xB0
    · exact x.open_comes f m e8 H v K lo hi (O.vacant f.map kl wh.1 wh.2 low.1 (by omega)) one low.1 (by omega) low.2.1 low.2.2 fun _ => by omega
    obtain ⟨a, b⟩ := ways _ (fun a ha => kl a (List.mem_append_right _ ha)) wh.1 wh.2
    refine x.hit_comes f m e8 H v K lo hi w a b ⟨by omega, l⟩ ?_ one
    by_cases a : placeR c1.p.ram < 778240
    · exact .inl a
    rcases u8_split (c1.p.ram 0xCE) 0x97 with y | y
    · exact .inr (.inl y)
    rcases u8_split (c1.p.ram 0xCE) 0xB0 with y' | y'
    · exact absurd ⟨by omega, y, y'⟩ low
    · exact .inr (.inr y')
  exact fun k c' y => (t.2 k c' y).2.ram.2

/-- **One tick for a Mario of any size, from pixel 3009.5 to 3162**: how it ends (`NextR`), that he does not pass the pole below its top (`Past`), and `Coming` again. -/
theorem rover_comes (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram) (K : Coming c.p.ram)
    (A : Ahead c.p.ram) (O : Cleared c.p.ram) (lo : 770432 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 809472)
    (ways : ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Overhead q ∧ Soled q)
    (whole : 807296 ≤ placeR c.p.ram → Whole c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ NextR n c c' ∧ (c'.p.ram 0x0E = 8 → Past c.p.ram c'.p.ram ∧ ((c'.p.ram 0x709, c'.p.ram 0x70A) ∈ FrontOf.pulls → Coming c'.p.ram)) := by
  have t := rover_past hn E S f H v lo (by omega) ways whole fun near one => K.brisk v S.aloft.toAiry near hi one
  have u := coming_tick hn E S f H v K A O lo hi ways
  refine ⟨t.1, fun m c' y => ?_⟩
  obtain ⟨a, b, N, p⟩ := t.2 m c' y
  refine ⟨a, b, N, fun e8 => ⟨p e8, ?_⟩⟩
  cases N with
  | paused so ro _ _ => exact u m c' y e8 so.aloft.toAiry ro
  | goes so ro _ _ _ _ => exact u m c' y e8 so.aloft.toAiry ro
  | hurt _ o => exact absurd e8 o.ne
  | leaves _ o => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))
  | grabs _ o _ => rcases o with o | o <;> (rw [o] at e8; exact absurd e8 (by decide))

#print axioms coming_tick
#print axioms rover_comes
end Smb.Level.Surface.Steer
