import Smb.Level.Surface.SideTail
import Smb.Level.Surface.RoverFar
import Smb.Level.Surface.EightFit
import Smb.Level.Surface.ScreenEdge

/-!
# Whoever takes the pole from a `Rear` state hangs on its left side

`Rear r`: the screen's left edge is at pixel 3096 or left of it. `$755` in front of the frame is his distance from it, but for 4 pixels (`Scrolls 1536`, `scrolls_near`), so the screen moves only if he is 76 pixels right of its edge.
By the pole he is then 16 pixels or more from the edge in the collision (`Rear.face`), and the ROM turns him right (`$33` = 1): `side_tick`, at any size; `Fitted.side` for the first ten moves.
-/
namespace Smb.Level.Surface.Eighth
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Halt

theorem looks_trip {r r' : Ram} (t : Trip true true modeS (effs2 tailS) r r') : ∀ a ∈ looks, r' a = r a := by
  refine Trip.inv (fun x => ∀ a ∈ looks, x a = r a) (fun m' hm x y k h => ?_) (fun s hs x y k g => ?_) t fun _ _ => rfl
  · simp only [effs2, tailS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact fun a ha => (k.1 a ha).trans (h a ha)
  · have hit {x y : Ram} (k : Play.Struck [9, 0xA, 0xB, 0xC] x y) (g : ∀ a ∈ looks, x a = r a) : ∀ a ∈ looks, y a = r a :=
      fun a ha => (k.2.2.2.2.1 a (by revert a; decide) (by revert a; decide) (by revert a; decide) (by revert a; decide)).trans (g a ha)
    simp only [effs2, tailS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hit k g
    · exact hit k g
    · obtain ⟨F, hF, _, _, _, _, same⟩ : Did footFam x y := k
      obtain rfl := List.mem_singleton.1 hF
      exact fun a ha => (same a (by revert a; decide) (by revert a; decide)).trans (g a ha)
    · exact fun a ha => (k.2 a ha).trans (g a ha)

attribute [local irreducible] late last in
theorem looks_tail {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (z : c.p.ram 0x0E = 4) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ ∀ a ∈ looks, c'.p.ram a = c.p.ram a := by
  have k : Has (elseB 4).cells c.p.ram := fun d hd => by
    rcases List.mem_cons.1 (show d ∈ (0x0E, VS.set [4]) :: bodyC from hd) with rfl | hd
    · simp [VS.mem, z]
    · exact b d hd
  have f : last.Fit (elseB 4) c := by
    have f := h.fit k
    have m := f.mem.widen late_last
    exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
  rw [late_spec, ← last_spec]
  refine (Area.trip last_limits (Area.routine last_loader) tailS _ _ _ _ looks_table (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f
    (Needs2.trivial (fun j hj r => by
      simp only [tailS, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> exact True.intro) _)).mono fun c' T => ?_
  cases T with
  | done a _ _ _ _ t => exact ⟨a.pc, looks_trip t⟩
  | fit l e => cases e

end Smb.Level.Surface.Eighth

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon
open Smb.Level.Surface.Wide (Rear scrolls_seen place_gap hc_moved)
open Smb.Level.Surface.Eighth (looks looks_tail)
open Smb.Bound.SpeedLink (HC hc)

variable {r s q : Ram} {k n : Nat} {c : Plan.Core}

/-- **In the collision by the pole he is 16 pixels or more from the screen's edge.** -/
theorem Rear.face (R : Rear r) (sn : Wide.Scrolls 1536 (hc r).D (r 0x755)) (f : Fit8 r) (m : late.Mem r) (h : Same r s) (mv : Moved s q) (p : NearPole q) : faceOf q = 1 := by
  have d := h.dry (mem_dry m).1
  have ed : Stride.edge (hc s) = true := by rw [h.edge]; exact f.edge
  have wo : (hc s).L < 0xFF00 := by rw [h.left]; exact f.world
  have ok := Stride.speed_ok (r := s) (by rw [h _ (by decide)]; exact f.speed)
  have i := h.inside f.inside
  have sn' : Wide.Scrolls 1536 (hc s).D (s 0x755) := by
    rw [show (hc s).D = (hc r).D by simp only [hc, HC.D, HC.L, HC.P, h 0x6D (by decide), h 0x86 (by decide), h 0x71A (by decide), h 0x71C (by decide)], h 0x755 (by decide)]; exact sn
  obtain ⟨lr, hm⟩ := hc_moved d.spring
  have hq : hc q = _ := (agree_hc mv.agree).trans hm
  obtain ⟨_, k2, _⟩ := sn' (hc s) (Stride.speed s) (s 0x723) lr ok ed wo i rfl rfl
  rw [← hq] at k2
  obtain ⟨_, _, _, g2⟩ := place_move d.spring (by rw [h _ (by decide)]; exact f.speed) ed wo i
  rw [← agree_hc mv.agree] at g2
  have g2 := UInt16.le_iff_toNat_le.1 g2
  have L : (hc r).L.toNat ≤ 3096 := R
  have far : 16 ≤ (hc q).D.toNat ∧ (hc q).D.toNat ≤ 239 := by
    refine ⟨?_, g2⟩
    rcases k2 with e | e
    · rw [h.left] at e
      have g := place_gap (r := q) (by unfold Wide.gap; exact Nat.le_trans g2 (by decide)) (by rw [e]; exact UInt16.lt_iff_toNat_lt.2 (Nat.lt_of_le_of_lt L (by decide)))
      have p := p.1
      have e := congrArg UInt16.toNat e
      unfold Wide.gap at g
      omega
    · omega
  have low : (hc q).D.toUInt8 = q 0x86 - q 0x71C := by simp only [hc, HC.D, HC.P, HC.L, Smb.Bound.SpeedLink.pos16]; bv_decide
  unfold faceOf
  rw [← low]
  have : ¬ (hc q).D.toUInt8 < 16 := by
    rw [UInt8.lt_iff_toNat_lt, UInt16.toNat_toUInt8, show (16 : UInt8).toNat = 16 from rfl]; omega
  simp [this]

/-- **What is said of the end of the frame.** `$B5` = 0 behind the grab is excluded by `Grabbed.screen`. -/
def Left9 (r' : Ram) : Prop := r' 0x0E = 4 ∨ r' 0x0E = 5 → r' 0x33 = 1 ∨ r' 0xB5 = 0
theorem Left9.of_ne {r' : Ram} (h : r' 0x0E ≠ 4 ∧ r' 0x0E ≠ 5) : Left9 r' := fun k => (k.elim h.1 h.2).elim
theorem Left9.hurt {r' : Ram} (h : Hurt r') : Left9 r' := by
  have o := h.1
  unfold Hits.Out at o
  exact .of_ne ⟨fun e => by rw [e] at o; exact absurd o (by decide), fun e => by rw [e] at o; exact absurd o (by decide)⟩

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem foe_out : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges hitRanges a = false := by decide

/-- **At the enemies**: he goes on, or he holds the pole and looks right. -/
structure AtS (n : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top c
  body : Has bodyC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  herd : Herd n n c.p.ram
  how : (∃ m, Right m c.p.ram) ∨ c.p.ram 0x0E = 4 ∧ c.p.ram 0x33 = 1

/-- **By the pole.** -/
theorem Strides.post_side (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (H : Herd n n r) (p : AtPost c.p.ram) (one : faceOf c.p.ram = 1) :
    Thru late.spec [] c (AtS n r) := by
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
    exact .inl (f.right m x.steered.same x.moved x.box sc e8 b1 (by omega) (by omega))
  | pole on held =>
    obtain ⟨u, v, eu, ev, k⟩ := held
    exact .inr ⟨by rw [kc _ (by decide), ← ev]; exact k.routine, by rw [kc _ (by decide), ← ev, k.facing, eu]; exact one⟩

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ [0x0E, 0x6D, 0x86, 0x400]).all
    fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- **Above the screen.** -/
theorem Strides.sky_side (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (H : Herd n n r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936) (z : c.p.ram 0xB5 = 0) :
    Thru late.spec V c (AtS n r) := by
  have b := behind_of x.stack x.steer
  have kc : Has skyC c.p.ram := fun d hd => by
    simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, z]
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
  refine (sky_run x.here kc).mono fun d ⟨h', s', _⟩ => ?_
  have e := clear_of s' sky_out
  have b1 : By1 c.p.ram d.p.ram := By1.still fun a ha => e a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp)
  have mo := f.moved m x.steered.same x.moved
  refine ⟨h', fun (y : UInt16 × VS) hy => ?_, fun a ha => (e a (by simp [ha])).trans (x.base a ha), H.same fun a ha => (e a (by simp [ha])).trans (x.held a ha),
    .inl (f.right m x.steered.same x.moved x.box (fun a ha => e a (by simp [ha])) ((e _ (by simp)).trans x.eight.1) b1 (by omega) (by omega))⟩
  rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (List.mem_map_of_mem hy)))))]
  exact b y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))

/-- **What is said of the end of the frame.** -/
def Leftward (r' : Ram) : Prop := r' 0x0E = 4 ∨ r' 0x0E = 5 → r' 0x33 = 1
theorem Leftward.of_ne {r' : Ram} (h : r' 0x0E ≠ 4 ∧ r' 0x0E ≠ 5) : Leftward r' := fun k => (k.elim h.1 h.2).elim
theorem Leftward.out {r' : Ram} (o : Hits.Out r') : Leftward r' := by
  unfold Hits.Out at o
  exact .of_ne ⟨fun e => by rw [e] at o; exact absurd o (by decide), fun e => by rw [e] at o; exact absurd o (by decide)⟩

/-- **From the enemies to the end of the frame.** -/
theorem AtS.ends (hn : n ≤ 401) (x : AtS n r c) : Thru late.spec V c (late.Ran (fun _ r' => Leftward r') r) := by
  rcases x.how with ⟨m, g⟩ | ⟨does, look⟩
  · refine (Hits.half_path hn hn x.here x.body x.herd g).mono fun c2 P => ⟨P.here, P.flags, P.mem, P.two, fun i hi => (P.same i hi).trans (x.saved i hi), ?_⟩
    rcases P.rel.2.2 with o | ⟨e, _⟩
    · exact .out o
    · exact .of_ne (by rw [e]; decide)
  · refine (Thru.both (else_half (by omega) (.inr (.inl rfl)) x.here x.body x.herd does) (looks_tail x.here x.body does) (List.mem_singleton.2 rfl)
      (fun _ R => R.here.pc) (fun _ x => x.1)).mono fun c2 ⟨R, _, own⟩ =>
        ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), fun _ => (own 0x33 (by decide)).trans look⟩

/-- Short of the pole he does not hold it. -/
theorem Strides.short_side (hn : n ≤ 401) (x : Strides r s c) (w : Rested r) (H : Herd n n r) (p : Short c.p.ram) :
    Thru late.spec V c (late.Ran (fun _ r' => Leftward r') r) := by
  have one : Thru late.spec V c (late.Ran (fun _ _ => True) r) := by
    refine (Falling.collide_run Falling.run_checked x.here (behind_of x.stack x.steer)).bind fun d ⟨h, b, sv, C⟩ => ?_
    have sr (i : UInt16) (hi : i ∈ saved) : d.p.ram i = r i := (sv i hi).trans (x.base i hi)
    have Hd := C.herd (H.same x.held)
    have gone (e : d.p.ram 0x0E = 3 ∨ d.p.ram 0x0E = 4 ∨ d.p.ram 0x0E = 6) : Thru late.spec V d (late.Ran (fun _ _ => True) r) :=
      (else_half (by omega) e h b Hd rfl).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), True.intro⟩
    rcases Collided.mode C x.eight.1 with e | e | e | e
    · have two := Collided.two C e
      have w8 : Armed d.p.ram := armed_of w ((two _ (by simp)).trans x.stomp) fun k hk g => (Falling.Collided.untouched C).downed hk (x.downed hk g)
      exact (half_wide (by omega) (by omega) h b Hd e ((two _ (by simp)).trans x.eight.2) ((Collided.fast C e _ (by decide)).trans x.free) w8).mono fun _ R =>
        ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), True.intro⟩
    · exact gone (.inl e)
    · exact gone (.inr (.inr e))
    · exact gone (.inr (.inl e))
  exact (Thru.both one (short_end x.here x.stack x.steer x.falls.state p) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
    fun _ ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, .of_ne o.ne⟩

/-- **Whoever takes the pole from a `Rear` state hangs on its left side** (`$33` = 1: he looks right), at any size, from pixel 3009.5 to 3184.5. -/
theorem side_tick {c c' : Plan.Core} {k : Nat} (hn : n ≤ 401) (E : Entry late.Between c) (play : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0) (w : Rested c.p.ram)
    (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (lo : 770432 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 815232) (R : Rear c.p.ram) (sn : Wide.Scrolls 1536 (hc c.p.ram).D (c.p.ram 0x755))
    (t : Tick oneOne c k c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) : c'.p.ram 0x33 = 1 := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := play
  refine ((late_tick (R := fun _ r' => Leftward r') E fun d h' hf e => ?_).2 k c' t).2.ram.2 on
  have two := E.ram.two
  rw [← e] at m f H e8 z7 z lo hi w two R sn
  refine (stride_with rest_follows h' hf two m f.toFit7 e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, _⟩
  · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .of_ne (by rw [k.1.same _ (all_cell (by decide)), e8]; decide)⟩
  have wh := f.moved m x.steered.same x.moved
  by_cases p : AtPost c1.p.ram
  · exact (x.post_side f m e8 H p (Rear.face R sn f m x.steered.same x.moved p.1)).bind fun c2 M => Thru.drop (M.ends hn)
  by_cases zero : c1.p.ram 0xB5 = 0
  · exact Thru.drop ((x.sky_side f m H lo (by omega) zero).bind fun c2 M => M.ends hn)
  have one := (byte_two (f.low m e8 x.steered.same x.moved)).resolve_left zero
  have l : placeR c1.p.ram < 802816 := by
    rcases (by omega : placeR c1.p.ram < 802816 ∨ 802816 ≤ placeR c1.p.ram) with l | l
    · exact l
    · exact absurd ⟨⟨l, by omega⟩, one⟩ p
  exact Thru.drop (x.short_side hn w H ⟨by omega, l⟩)

/-- The same from a state of the first ten moves behind the node. -/
theorem Fitted.side {c c' : Plan.Core} {m : Nat} (hk : k ≤ 9) (hn : n ≤ 401) (h : Fitted k n c) (R : Rear c.p.ram)
    (sn : Wide.Scrolls 1536 (hc c.p.ram).D (c.p.ram 0x755)) (t : Tick oneOne c m c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) : c'.p.ram 0x33 = 1 := by
  have lo := h.eight.low
  have hi := h.eight.high
  exact side_tick hn h.eight.entry ⟨h.eight.does, h.eight.free, h.eight.size⟩ h.eight.rested h.fit h.eight.herd (by omega) (by omega) R sn t on

#print axioms side_tick
end Smb.Level.Surface.Steer
