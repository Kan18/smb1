import Smb.Level.Surface.EdgeReach
import Smb.Level.Surface.GripTail4
import Smb.Level.Surface.GripPass
import Smb.Level.Surface.GripRoute

/-!
# The tick of a grab: the state behind his routine

`caught_tick`: whoever holds the pole behind a tick was at pixel 3158 or further behind his routine in it (`Holds.from56`), before the pole moved him, and the screen's edge has stayed since. `pole_tail`: from the
enemies to the end of the frame, holding the pole, his cells and the screen's stay (`Grip.grip_tail4`).
-/

local notation "begin_" => 770432
local notation "columns" => 802816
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

/-! ## On the pole, from the enemies on -/

attribute [local irreducible] late last in
theorem pole_tail {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (z : c.p.ram 0x0E = 4) (z0 : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ Drift c.p.ram c'.p.ram := by
  obtain ⟨hint, ok⟩ := Grip.grip_tail4
  have k : Has (Grip.endG 4).cells c.p.ram := fun d hd => by
    simp only [Grip.endG, tailBox, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, z]
    · exact b _ (by simp [bodyC])
    · exact b _ (by simp [bodyC])
    · exact b _ (by simp [bodyC])
    · exact b _ (by simp [bodyC])
    · simp [VS.mem, z0]
    · simp [VS.mem, z7]
    · exact b _ (by simp [bodyC])
  have f : last.Fit (Grip.endG 4) c := by
    have f := h.fit k
    have m := f.mem.widen late_last
    exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
  rw [late_spec, ← last_spec]
  refine (Area.trip last_limits (Area.routine last_loader) Grip.tail _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f (Needs2.trivial Grip.tail_free _)).mono fun c' T => ?_
  cases T with
  | done a _ _ _ _ t => exact ⟨a.pc, (Grip.grip_tail rfl t).1.drift⟩
  | fit l e => cases e

/-! ## The tick -/

/-- **Who holds the pole behind the tick**: `s` and `q` are the states in front of his routine and behind it. -/
def Caught (r r' : Ram) : Prop := (r' 0x0E = 4 ∨ r' 0x0E = 5) → ∃ s q, Steered r s ∧ Moved s q ∧ 808448 ≤ placeR q ∧ r' 0x71A = q 0x71A ∧ r' 0x71C = q 0x71C

theorem NotOn.caught {r r' : Ram} (h : NotOn r r') : Caught r r' := fun k => absurd k h

/-- **By the pole**: he goes on, or it has taken him. -/
theorem Strides.post_caught (hn : n ≤ 401) (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (H : Herd n n r) (V' : Straight r) (p : AtPost c.p.ram) :
    Thru late.spec V c (late.Ran Caught r) := by
  obtain ⟨si, so⟩ := f.site m z x.steered x.moved r8 p
  refine (the_hit x.here x.stack si so).bind fun c3 ⟨h3, k3, hit, hm⟩ => (from_collision_time h3 k3).bind fun c4 ⟨h4, b, a4, s4, _⟩ => ?_
  have kc (i : UInt16) (hi : i ∈ cells) : c4.p.ram i = c3.p.ram i := a4 i (all_cell hi)
  have sv (i : UInt16) (hi : i ∈ saved) : c4.p.ram i = r i := (s4 i hi).trans ((hm i (saved_out i hi).1 (saved_out i hi).2).trans (x.base i hi))
  have Hd : Herd n n c4.p.ram := H.same fun i hi => by
    have k := foe_kept i hi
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
    have A : AtO n r c4 := ⟨⟨h4, b, sv, Hd, .inl (FitW.right f.toFitW m z x.steered x.moved x.box sc e8 b1 (by omega) (by omega))⟩, e8⟩
    exact (A.ends hn).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel.caught⟩
  | pole on held =>
    have near := near_of si so
    have a := UInt8.le_iff_toNat_le.1 (on.from56 (near.imp_right fun a => ⟨a, x.straight V'⟩))
    have pg : c.p.ram 0x6D = 0x0C := near.elim (·.page) (·.page)
    have pl : placeR c.p.ram = 256 * (256 * (c.p.ram 0x6D).toNat + (c.p.ram 0x86).toNat) + (c.p.ram 0x400).toNat := by
      unfold placeR; generalize (c.p.ram 0x6D).toNat = a, (c.p.ram 0x86).toNat = b, (c.p.ram 0x400).toNat = d; omega
    rw [pg] at pl
    rw [show (0x56 : UInt8).toNat = 86 from rfl] at a
    rw [show (0x0C : UInt8).toNat = 12 from rfl] at pl
    obtain ⟨u, v, _, ev, kk⟩ := held
    have e4 : c4.p.ram 0x0E = 4 := (kc _ (by decide)).trans (by rw [← ev]; exact kk.routine)
    have o {i : UInt16} (h1 : i ∈ cells) (h2 : i < 0x800 ∧ inRanges hitRanges i = false) : c4.p.ram i = c.p.ram i := (kc i h1).trans (hm i h2.1 h2.2)
    have z0 : c4.p.ram 0x70B = 0 := (o (by decide) (by decide)).trans x.eight.2
    have z7 : c4.p.ram 0x747 = 0 := (o (by decide) (by decide)).trans x.free
    refine (Thru.both (else_half (by omega : n ≤ 5000) (.inr (.inl rfl)) h4 b Hd e4) (pole_tail h4 b e4 z0 z7) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)).mono
      fun _ ⟨R, _, D⟩ => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sv i hi), fun _ => ⟨s, c.p.ram, x.steered, x.moved, by omega, ?_, ?_⟩⟩
    · exact (D.own _ (by decide)).trans (o (by decide) (by decide))
    · exact (D.own _ (by decide)).trans (o (by decide) (by decide))

/-- **The tick of a grab**, at any size, anywhere on the screen. -/
theorem caught_tick {c c' : Plan.Core} {k : Nat} (hn : n ≤ 401) (E : Entry late.Between c) (play : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0) (w : Rested c.p.ram)
    (f : FitE c.p.ram) (H : Herd n n c.p.ram) (V' : nearby ≤ placeR c.p.ram → Straight c.p.ram) (lo : begin_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < 809472) (t : Tick oneOne c k c') : Caught c.p.ram c'.p.ram := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := play
  refine ((late_tick (R := Caught) E fun d h' hf e => ?_).2 k c' t).2.ram.2
  have two := E.ram.two
  rw [← e] at m f H e8 z7 z lo hi w two V'
  refine (stride_wide rest_follows h' hf two m f.toFitW e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, _⟩
  · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits)
      ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, NotOn.caught (.of_ne (by rw [k.1.same _ (all_cell (by decide)), e8]; decide))⟩
  have wh := f.moved m z x.steered x.moved
  by_cases p : AtPost c1.p.ram
  · have q := p.1
    unfold NearPole at q
    exact Thru.drop (x.post_caught hn f m z e8 H (V' (by omega)) p)
  by_cases zero : c1.p.ram 0xB5 = 0
  · exact Thru.drop (((x.edge_sky_off f m z H lo (by omega) zero).bind fun c2 M => M.ends hn).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel.caught⟩)
  have one := (byte_two (f.low_page m x.steered.same e8 x.moved)).resolve_left zero
  have l : placeR c1.p.ram < columns := by
    rcases (by omega : placeR c1.p.ram < columns ∨ columns ≤ placeR c1.p.ram) with l | l
    · exact l
    · exact absurd ⟨⟨l, by omega⟩, one⟩ p
  have sh : Short c1.p.ram := ⟨by omega, l⟩
  exact Thru.drop ((Thru.both (x.short_side hn w H sh) (short_end x.here x.stack x.steer x.falls.state sh) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
    fun _ ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, NotOn.caught (.of_ne o.ne)⟩)

#print axioms caught_tick
end Smb.Level.Surface.Steer
