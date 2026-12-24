import Smb.Level.Surface.EdgeSide
import Smb.Level.Surface.HangRim
import Smb.Level.Surface.WideWhole

/-!
# Where he is in front of a grab, without the stage at the pole

`edge_reach`: who takes the pole in this tick is at pixel 3155.5 or further in front of it: the pole takes hold of him from pixel 3158 on (`Holds.from56`). Of the map only `Straight` is asked for besides `FitE`.
`edge_off`: the same the other way round.
-/

/-- Pixel 3009.5: the goombas are left of him. -/
local notation "begin_" => 770432
/-- Pixel 3136: the first column of the map by the pole. -/
local notation "columns" => 802816
/-- Pixel 3162: the middle of the pole. -/
local notation "mast" => 809472
/-- Pixel 3155.5: 640 left of the first pixel at which the pole takes hold of him. -/
local notation "reach" => 807808
/-- Pixel 3133.5: 640 left of the first column of the map by the pole. -/
local notation "nearby" => 802176

namespace Smb.Level.Surface.Steer
set_option maxRecDepth 4000
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon
open Smb.Bound.SpeedLink (HC hc)

variable {r s q e : Ram} {k n : Nat} {c : Plan.Core}

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem foe_out : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges hitRanges a = false := by decide

/-- His routine leaves the cells around the pole alone. -/
theorem shaft_moved : ((List.range 0x800).all fun a => !shaft a.toUInt16 || (cells.contains a.toUInt16 && !inRanges moveRanges a.toUInt16)) = true := by native_decide
theorem Strides.straight (x : Strides r s c) (h : Straight r) : Straight c.p.ram := by
  intro a ha n
  have l : a < 0x800 := by revert ha; unfold shaft; bv_decide
  have t := List.all_eq_true.1 shaft_moved a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 l))
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, ha] at t
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at t
  rw [x.moved.same a l t.2, x.steered.same a t.1]
  exact h a ha n

/-- At the enemies, and he goes on. -/
structure AtO (n : Nat) (r : Ram) (c : Plan.Core) : Prop where
  at_ : AtS n r c
  goes : c.p.ram 0x0E = 8

/-- **By the pole, but too far left for it**: he goes on. -/
theorem Strides.edge_post_off (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (H : Herd n n r) (V : Straight r) (hi : placeR r < reach) (p : AtPost c.p.ram) :
    Thru late.spec [] c (AtO n r) := by
  obtain ⟨si, so⟩ := f.site m z x.steered x.moved r8 p
  refine (Thru.drop (the_hit x.here x.stack si so)).bind fun c3 ⟨h3, k3, hit, hm⟩ => (Thru.drop (from_collision_time h3 k3)).mono fun c4 ⟨h4, b, a4, s4, _⟩ => ?_
  have kc (i : UInt16) (hi : i ∈ cells) : c4.p.ram i = c3.p.ram i := a4 i (all_cell hi)
  suffices R : c4.p.ram 0x0E = 8 ∧ ∃ m, Right m c4.p.ram from
    ⟨⟨h4, b, fun i hi => (s4 i hi).trans ((hm i (saved_out i hi).1 (saved_out i hi).2).trans (x.base i hi)), H.same fun i hi => by
      have k := foe_kept i hi
      rw [a4 i (all_cell (foe_cell k)), hm i (foe_out i k).1 (foe_out i k).2, x.held i hi], .inl R.2⟩, R.1⟩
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
    exact ⟨e8, FitW.right f.toFitW m z x.steered x.moved x.box sc e8 b1 (by omega) (by omega)⟩
  | pole on _ =>
    exfalso
    have near := near_of si so
    have a := UInt8.le_iff_toNat_le.1 (on.from56 (near.imp_right fun a => ⟨a, x.straight V⟩))
    have pg : c.p.ram 0x6D = 0x0C := near.elim (·.page) (·.page)
    have mo := (f.moved m z x.steered x.moved).2
    have pl : placeR c.p.ram = 256 * (256 * (c.p.ram 0x6D).toNat + (c.p.ram 0x86).toNat) + (c.p.ram 0x400).toNat := by
      unfold placeR; generalize (c.p.ram 0x6D).toNat = a, (c.p.ram 0x86).toNat = b, (c.p.ram 0x400).toNat = d; omega
    rw [pg] at pl
    rw [show (0x56 : UInt8).toNat = 86 from rfl] at a
    rw [show (0x0C : UInt8).toNat = 12 from rfl] at pl
    omega

/-- Not on the pole. -/
def NotOn (_ r' : Ram) : Prop := ¬ (r' 0x0E = 4 ∨ r' 0x0E = 5)

theorem NotOn.of_ne {r r' : Ram} (h : r' 0x0E ≠ 4 ∧ r' 0x0E ≠ 5) : NotOn r r' := fun k => k.elim h.1 h.2

/-- **From the enemies to the end of the frame.** -/
theorem AtO.ends (hn : n ≤ 401) (x : AtO n r c) : Thru late.spec V c (late.Ran NotOn r) := by
  obtain ⟨x, e8⟩ := x
  rcases x.how with ⟨m, g⟩ | ⟨does, _⟩
  · refine (Hits.half_path hn hn x.here x.body x.herd g).mono fun c2 P => ⟨P.here, P.flags, P.mem, P.two, fun i hi => (P.same i hi).trans (x.saved i hi), ?_⟩
    rcases P.rel.2.2 with o | ⟨e, _⟩
    · unfold Hits.Out at o
      exact .of_ne ⟨fun e => by rw [e] at o; exact absurd o (by decide), fun e => by rw [e] at o; exact absurd o (by decide)⟩
    · exact .of_ne (by rw [e]; decide)
  · rw [e8] at does; exact absurd does (by decide)

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ [0x0E, 0x6D, 0x86, 0x400]).all
    fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- **Above the screen** (`edge_sky_side`). -/
theorem Strides.edge_sky_off (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (H : Herd n n r) (lo : begin_ ≤ placeR r) (hi : placeR r < 1047936) (zero : c.p.ram 0xB5 = 0) :
    Thru late.spec V c (AtO n r) := by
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
  refine ⟨⟨h', fun (y : UInt16 × VS) hy => ?_, fun a ha => (e a (by simp [ha])).trans (x.base a ha), H.same fun a ha => (e a (by simp [ha])).trans (x.held a ha),
    .inl (FitW.right f.toFitW m z x.steered x.moved x.box (fun a ha => e a (by simp [ha])) ((e _ (by simp)).trans x.eight.1) b1 (by omega) (by omega))⟩, (e _ (by simp)).trans x.eight.1⟩
  rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (List.mem_map_of_mem hy)))))]
  exact b y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))

/-- **Left of pixel 3155.5 nobody takes the pole**, at any size, anywhere on the screen. -/
theorem edge_off {c c' : Plan.Core} {k : Nat} (hn : n ≤ 401) (E : Entry late.Between c) (play : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0) (w : Rested c.p.ram)
    (f : FitE c.p.ram) (H : Herd n n c.p.ram) (V : nearby ≤ placeR c.p.ram → Straight c.p.ram) (lo : begin_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < reach) (t : Tick oneOne c k c') :
    ¬ (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := play
  refine ((late_tick (R := NotOn) E fun d h' hf e => ?_).2 k c' t).2.ram.2
  have two := E.ram.two
  rw [← e] at m f H e8 z7 z lo hi w two V
  refine (stride_wide rest_follows h' hf two m f.toFitW e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, _⟩
  · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .of_ne (by rw [k.1.same _ (all_cell (by decide)), e8]; decide)⟩
  have wh := f.moved m z x.steered x.moved
  by_cases p : AtPost c1.p.ram
  · have q := p.1
    unfold NearPole at q
    exact (x.edge_post_off f m z e8 H (V (by omega)) hi p).bind fun c2 M => Thru.drop (M.ends hn)
  by_cases zero : c1.p.ram 0xB5 = 0
  · exact Thru.drop ((x.edge_sky_off f m z H lo (by omega) zero).bind fun c2 M => M.ends hn)
  have one := (byte_two (f.low_page m x.steered.same e8 x.moved)).resolve_left zero
  have l : placeR c1.p.ram < columns := by
    rcases (by omega : placeR c1.p.ram < columns ∨ columns ≤ placeR c1.p.ram) with l | l
    · exact l
    · exact absurd ⟨⟨l, by omega⟩, one⟩ p
  have sh : Short c1.p.ram := ⟨by omega, l⟩
  exact Thru.drop ((Thru.both (x.short_side hn w H sh) (short_end x.here x.stack x.steer x.falls.state sh) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
    fun _ ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, .of_ne o.ne⟩)

/-- **In front of a grab he is at pixel 3155.5 or further.** -/
theorem edge_reach {c c' : Plan.Core} {k : Nat} (hn : n ≤ 401) (E : Entry late.Between c) (play : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0) (w : Rested c.p.ram)
    (f : FitE c.p.ram) (H : Herd n n c.p.ram) (V : nearby ≤ placeR c.p.ram → Straight c.p.ram) (lo : begin_ ≤ placeR c.p.ram) (t : Tick oneOne c k c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) :
    reach ≤ placeR c.p.ram :=
  Int.not_lt.1 fun hi => edge_off hn E play w f H V lo hi t on

#print axioms edge_off
#print axioms edge_reach
end Smb.Level.Surface.Steer
