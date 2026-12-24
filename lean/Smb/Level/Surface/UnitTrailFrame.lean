import Smb.Level.Surface.UnitTrail
import Smb.Level.Surface.UnitTrailTime
import Smb.Level.Surface.LateStand

/-!
# A frame of normal control before the pole, up to the enemies, as a step of the path

`Able r`: what is asked of a state between two frames. `half_way`: from `$808F` such a frame is paused, or at the enemies (`$AEF6`) he is `Midst`: he took a step `Real`, or he
holds the pole and the frame is `Grabs`, or he has gone into a pipe or fallen into a hole. At the columns of the pole and on the screen the collision is `the_hit`. Elsewhere it is
the named hypothesis `Elsewise`. `Met` is all that is known of the frame there, for the enemies' half: with the hypothesis `Boxes` his box is in it.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon
open Smb.Bound.SpeedLink (hc speedOk)
open Smb.Routine.EnemyBox (at16)

/-- **What is asked of a state between two frames.** -/
structure Able (r : Ram) : Prop where
  steer : Has stSteer r
  airy : Falling.Airy r
  state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2
  grounded : Grounded r
  speed : speedOk (r 0x57) = true
  edge : Stride.edge (hc r) = true
  world : (hc r).L < 0xFF00
  inside : Inside r
  /-- He is not below the screen, before the frame and behind his movement. -/
  page : r 0xB5 ≤ 1
  low : ∀ s q, Steered r s → Moved s q → q 0xB5 ≤ 1
  /-- From pixel 3133.5 on, from where a frame can take him to the four columns, the map is there. -/
  map : 802176 ≤ placeR r → Ground r
  /-- Pixel 2683 to 3184.5: his collision is short of the pole (from pixel 2672 on) or at its columns. -/
  wide : 686848 ≤ placeR r ∧ placeR r < 815232
  /-- He is small. -/
  small : r 0x756 = 0
  /-- The game time is not 0, and its digits are digits. -/
  time : r 0x7F8 ≤ 9 ∧ r 0x7F9 ≤ 9 ∧ r 0x7FA ≤ 9 ∧ ¬ (r 0x7F8 = 0 ∧ r 0x7F9 = 0 ∧ r 0x7FA = 0)

/-- At the four columns of the pole, and on the screen. -/
def AtPost (q : Ram) : Prop := NearPole q ∧ q 0xB5 = 1

/-- What the collision and the rest up to the enemies do elsewhere. -/
structure Swept (q e : Ram) : Prop where
  /-- He goes on, or he has gone into a pipe (3) or fallen into a hole (6). -/
  does : e 0x0E = 8 ∨ e 0x0E = 3 ∨ e 0x0E = 6
  height : e 0x0E = 8 → tall e ≤ tall q
  push : e 0x0E = 8 → Pushes q e
  coins : (∀ a ∈ coinCells, q a < 0x30) → ∀ a ∈ coinCells, e a < 0x30
  herd : ∀ n, Herd n n q → Herd n n e
  time : Clocked q e
  /-- The frame counter, the freeze and his size stay. -/
  calm : ∀ a ∈ ([0x09, 0x747, 0x756] : List UInt16), e a = q a
  /-- At most a pixel to either side; the screen and his box stay. -/
  near : e 0x0E = 8 → at16 (e 0x6D) (e 0x86) = at16 (q 0x6D) (q 0x86) ∨ at16 (e 0x6D) (e 0x86) = at16 (q 0x6D) (q 0x86) + 1 ∨
    at16 (e 0x6D) (e 0x86) = at16 (q 0x6D) (q 0x86) - 1
  screen : ∀ a ∈ ([0x71A, 0x71B, 0x71C, 0x71D, 0x4AC, 0x4AE] : List UInt16), e a = q a

/-- **Named hypothesis: the collision where the pole is not**, or above the screen, from pixel 2672 to 3199. -/
def Elsewise : Prop := ∀ c : Plan.Core, Here 0xB15A 0xF7 .top c → Has stackC c.p.ram → Has stSteer c.p.ram → Fall.Falls c.p.ram → ¬ AtPost c.p.ram →
  684032 ≤ placeR c.p.ram ∧ placeR c.p.ram < 815872 →
  Thru late.spec V c fun d => Here 0xAEF6 0xF9 .top d ∧ Has bodyC d.p.ram ∧ (∀ a ∈ saved, d.p.ram a = c.p.ram a) ∧ Swept c.p.ram d.p.ram

/-- His box is the one for his place. -/
def Boxed (q : Ram) : Prop := HisBox q (at16 (q 0x6D) (q 0x86)) (edge16 q)

/-- **Named hypothesis: behind his movement his box is made.** This is `the_move` with one more line. `boxed` says it for `$B152` to `$B15A`; what is missing is that the two are
the same run (`Thru.move` passes `$B152` before its last step, and avoids `$B15A`). -/
def Boxes : Prop := ∀ c : Plan.Core, Here 0xB0E9 0xF7 .top c → Has stackC c.p.ram → c.p.ram 0x0E = 8 → Steady c.p.ram →
  Thru late.spec V c fun d => (Here 0xB15A 0xF7 .top d ∧ Has stackC d.p.ram ∧ Moved c.p.ram d.p.ram) ∧ Boxed d.p.ram

/-- **What is known of the frame at the enemies**: `r` before it, `e` at `$AEF6`. -/
inductive Met (r e : Ram) : Prop
  | post (s q v : Ram) (steered : Steered r s) (moved : Moved s q) (box : Boxed q) (at_ : AtPost q) (hit : Hit q v) (kept : ∀ i ∈ all, e i = v i)
  | far (s q : Ram) (steered : Steered r s) (moved : Moved s q) (box : Boxed q) (off : ¬ AtPost q) (swept : Swept q e)

/-- What the frame has done to him at the enemies. -/
inductive Did3 (r e : Ram) : Prop
  /-- A step of the path. -/
  | goes (s q : Ram) (same : Same r s) (does : e 0x0E = 8) (real : Real s q e)
  /-- He holds the pole. -/
  | grabs (s q : Ram) (same : Same r s) (does : e 0x0E = 4) (at_ : Grabs s q) (height : e 0xCE = sideInput q 0xCE)
  | leaves (does : e 0x0E = 3 ∨ e 0x0E = 6)

/-- At the enemies. -/
structure Midst (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top c
  body : Has bodyC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  coins : (∀ a ∈ coinCells, r a < 0x30) → ∀ a ∈ coinCells, c.p.ram a < 0x30
  herd : ∀ n, Herd n n r → Herd n n c.p.ram
  time : Clocked r c.p.ram
  turn : c.p.ram 0x09 = r 0x09 + 1
  free : c.p.ram 0x747 = 0
  small : c.p.ram 0x756 = 0
  met : Met r c.p.ram
  did : Did3 r c.p.ram

variable {r s q : Ram}

private theorem swim_ok : (gAt late.G 0x704).sub (.set [0]) = true := by native_decide
private theorem spring_ok : (gAt late.G 0x70E).sub (.set [0]) = true := by native_decide
private theorem land_ok : (gAt late.G 0x74E).sub (.set [1]) = true := by native_decide
theorem mem_dry (m : late.Mem r) : Fall.Dry r ∧ r 0x74E = 1 := by
  have c {a : UInt16} {v : UInt8} (k : (gAt late.G a).sub (.set [v]) = true) : r a = v := by simpa [VS.mem] using VS.sub_sound k (m.glob a)
  exact ⟨⟨c swim_ok, c spring_ok⟩, c land_ok⟩

section
variable (a : Able r) (m : late.Mem r) (h : Same r s)
include a h

theorem Able.eight : s 0x0E = 8 ∧ s 0x70B = 0 ∧ s 0x747 = 0 := by
  have k {i : UInt16} {v : UInt8} (hi : (i, VS.set [v]) ∈ stSteer) (hc : i ∈ cells) : s i = v := by rw [h i hc]; simpa [VS.mem] using a.steer _ hi
  exact ⟨k (by simp [stSteer]) (by decide), k (by simp [stSteer]) (by decide), k (by simp [stSteer]) (by decide)⟩

theorem Able.falls : Fall.Falls s :=
  ⟨by rw [h 0x9F (by decide), h 0x433 (by decide), h 0x70A (by decide)]; exact a.airy.speed, by rw [h 0x1D (by decide)]; exact a.state⟩

theorem Able.air : Falling.Airy s := a.airy.keeps (fun i hi => h i (by revert i; decide)) (.inl (h _ (by decide)))

theorem Able.ground : Grounded s := by
  have e := h.airOf
  exact ⟨by rw [h 0x1D (by decide), e]; exact a.grounded.air, by rw [h 0x1D (by decide), e]; exact a.grounded.floor⟩

include m
theorem Able.moves (one : s 0xB5 = 1) : Moves s where
  dry := h.dry (mem_dry m).1
  engine := (a.eight h).1
  one := one
  land := by rw [h _ (by decide), (mem_dry m).2]; decide
  falls := a.falls h
  row z := ((a.air h).row z).1
  speed := by rw [h _ (by decide)]; exact a.speed
  edge := by rw [h.edge]; exact a.edge
  world := by rw [h.left]; exact a.world
  inside := h.inside a.inside

theorem Able.steady : Steady s :=
  ⟨(a.falls h).state, Fall.walks (h.dry (mem_dry m).1) (a.falls h) (a.eight h).2.1⟩

theorem Able.gain (mv : Moved s q) {e : Ram} (p : Pushes q e) : placeR e ≤ placeR s + 640 :=
  p.gain (h.dry (mem_dry m).1) (by rw [h _ (by decide)]; exact a.speed) (by rw [h.edge]; exact a.edge) (by rw [h.left]; exact a.world) (h.inside a.inside) mv.agree

/-- Where the collision finds him. -/
theorem Able.where (mv : Moved s q) : 684032 ≤ placeR q ∧ placeR q < 815872 := by
  have sp : speedOk (s 0x57) = true := by rw [h _ (by decide)]; exact a.speed
  have p := (place_move (h.dry (mem_dry m).1).spring sp (by rw [h.edge]; exact a.edge) (by rw [h.left]; exact a.world) (h.inside a.inside)).2.1
  have p' : placeR q = _ := (place_same fun i hi => mv.agree i (path_mcell i hi)).trans p
  have b := (sv_16 _ (Stride.speed_ok (r := s) sp)).2.1
  have e : placeR s = placeR r := congrArg Foot.p h.foot
  have w := a.wide
  omega

theorem Able.sink (st : Steered r s) (mv : Moved s q) : Sink s q where
  dry := h.dry (mem_dry m).1
  engine := (a.eight h).1
  state := (a.falls h).state
  speed := vok_byte (a.falls h).speed
  move := mv.agree
  page := by rw [h _ (by decide)]; exact a.page
  page' := a.low s q st mv
end

theorem byte_two {b : UInt8} (h : b ≤ 1) : b = 0 ∨ b = 1 := by bv_decide

/-- From above the screen he does not come far in a frame. -/
theorem top_low (z : s 0xB5 = 0) (one : q 0xB5 = 1) (h : tall q ≤ tall s + 0x600) : q 0xCE ≤ 5 := by
  unfold tall high24 at h
  rw [z, one] at h
  generalize q 0xCE = a at *; generalize q 0x416 = b at *; generalize s 0xCE = c at *; generalize s 0x416 = d at *
  bv_decide

theorem near_px (n : NearPole q) : q 0x6D = 0x0C ∧ 0x40 ≤ q 0x86 ∧ q 0x86 < 0x73 := by
  obtain ⟨a, b⟩ := n
  unfold placeR at a b
  have h1 := (q 0x6D).toNat_lt; have h2 := (q 0x86).toNat_lt; have h3 := (q 0x400).toNat_lt
  refine ⟨UInt8.toNat_inj.1 ?_, UInt8.le_iff_toNat_le.2 ?_, UInt8.lt_iff_toNat_lt.2 ?_⟩
  · show (q 0x6D).toNat = 12; omega
  · show 64 ≤ (q 0x86).toNat; omega
  · show (q 0x86).toNat < 115; omega

/-- **At the pole's columns the collision is the one that is known.** -/
theorem Able.site (a : Able r) (m : late.Mem r) (st : Steered r s) (mv : Moved s q) (p : AtPost q) : Site q ∧ Soft4 q := by
  have h := st.same
  have near : 802176 ≤ placeR s := by
    have q0 : Pushes q q := .inl (Int.le_refl _)
    have := a.gain m h mv q0
    have := p.1.1
    omega
  have e : placeR s = placeR r := congrArg Foot.p h.foot
  obtain ⟨x, x1, x2⟩ := near_px p.1
  have t := mv.site (h.ground (a.map (by omega))) p.2 x x1 x2
  refine ⟨t, ?_⟩
  have k := a.sink m h st mv
  rcases byte_two k.page with z | one
  · -- he comes down from above the screen, and is not far below its top
    have c := top_low z p.2 k.step
    exact ⟨UInt8.le_trans c (by decide), fun x => (u8_absurd (by decide : (5 : UInt8) < 0xB0) (UInt8.le_trans x c)).elim⟩
  · exact Soon.soft_of (a.moves m h one) mv.agree p.2 (a.air h) (a.ground h)

/-! ## The frame -/

private theorem out_post : ∀ i ∈ coinCells, i < 0x800 ∧ inRanges moveRanges i = false := by decide
private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem coin_foe : ∀ i ∈ coinCells, i ∈ foes := by
  have : (coinCells.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem kept_out : ∀ i ∈ allKept.held, i < 0x800 ∧ inRanges moveRanges i = false := by
  have : (allKept.held.all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem foe_out : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, (a < 0x800 ∧ inRanges moveRanges a = false) ∧ inRanges hitRanges a = false := by decide
private theorem steer_out : ∀ d ∈ stSteer, d.1 < 0x800 ∧ inRanges moveRanges d.1 = false := by decide

/-- What `the_hit` made of him, as a step of the path or the grab. -/
theorem Able.did (a : Able r) (m : late.Mem r) (st : Steered r s) (mv : Moved s q) (p : AtPost q) {v e : Ram} (x : Hit q v) (k : ∀ i ∈ all, e i = v i) :
    Did3 r e := by
  have h := st.same
  obtain ⟨t, d⟩ := a.site m st mv p
  have kc (i : UInt16) (hi : i ∈ cells) : e i = v i := k i (all_cell hi)
  have sk := a.sink m h st mv
  cases x with
  | free off c =>
    have al : Alike (collided q) e :=
      ⟨(kc _ (by decide)).trans (c _ (by decide)), fun i hi => (kc i (by revert i; decide)).trans (c i (mcell_out (path_mcell i hi)))⟩
    have pu : Pushes q e := (hit_place t d).same al.2
    refine .goes s q h ?_ ⟨sk, by rw [al.tall]; exact hit_height t d, fun one _ => ⟨a.moves m h one, mv.agree, fun _ => t, fun _ => al.2, a.gain m h mv pu, pu.most⟩⟩
    rw [kc _ (by decide), c _ (by decide)]
    exact (collided_other q (by decide) (by decide) (by decide)).trans t.engine
  | pole on held =>
    obtain ⟨x, y, ex, ey, b⟩ := held
    refine .grabs s q h (by rw [kc _ (by decide), ← ey]; exact b.routine) ⟨sk, a.moves m h, a.air h, a.ground h, t, on⟩ ?_
    rw [kc _ (by decide), ← ey, b.height, ex]

/-- **From the start of a frame before the pole to the enemies.** -/
theorem half_way (E : Elsewise) (B : Boxes) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (a : Able c.p.ram) : Thru late.spec [] c fun c' => (Halted c.p.ram c' ∧ c'.p.ram 0x09 = c.p.ram 0x09) ∨ Midst c.p.ram c' := by
  refine (to_routine_time h hf h2 m a.steer).bind fun c1 k => ?_
  rcases k with ⟨k, k9⟩ | ⟨k, kt, k9⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) (.inl ⟨k, k9⟩)
  have s1 : Steered c.p.ram c1.p.ram := ⟨k.same, k.ticks⟩
  have eng := a.eight s1.same
  have stS : Has stSteer c1.p.ram := fun d hd => by
    simp only [stSteer, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, eng.1]
    · simp [VS.mem, eng.2.1]
    · simp [VS.mem, eng.2.2]
  refine (Thru.drop (B c1 k.here k.stack eng.1 (a.steady m s1.same))).bind fun c2 ⟨⟨h2, k2, m2⟩, bx⟩ => ?_
  have ag := m2.agree
  have sm := m2.same
  have t2 : Clocked c.p.ram c2.p.ram := fun i hi => (sm i (time_out i hi).1 (time_out i hi).2.1).trans (kt i hi)
  have sv2 : ∀ i ∈ saved, c2.p.ram i = c.p.ram i := fun i hi => (sm i (saved_out i hi).1.1 (saved_out i hi).1.2).trans (k.saved i hi)
  have n2 : c2.p.ram 0x09 = c.p.ram 0x09 + 1 := (sm _ (by decide) (by decide)).trans k9
  have f2' : c2.p.ram 0x747 = 0 := (sm _ (by decide) (by decide)).trans eng.2.2
  have z2 : c2.p.ram 0x756 = 0 := (sm _ (by decide) (by decide)).trans ((k.same _ (by decide)).trans a.small)
  have co2 : ∀ i ∈ coinCells, c2.p.ram i = c.p.ram i := fun i hi =>
    (sm i (out_post i hi).1 (out_post i hi).2).trans (k.same i (foe_cell (coin_foe i hi)))
  have hd2 : ∀ i ∈ allKept.held, c2.p.ram i = c.p.ram i := fun i hi =>
    (sm i (kept_out i hi).1 (kept_out i hi).2).trans (k.same i (foe_cell (foe_kept i hi)))
  by_cases p : AtPost c2.p.ram
  · obtain ⟨si, so⟩ := a.site m s1 m2 p
    refine (Thru.drop (the_hit h2 k2 si so)).bind fun c3 ⟨h3, k3, hit, hm⟩ => ?_
    refine (Thru.drop (from_collision_time h3 k3)).mono fun c4 ⟨h4, b, a4, s4, t4, n4⟩ => .inr ⟨h4, b, fun i hi => ?_, fun co i hi => ?_, fun n H => ?_, fun i hi => ?_,
      n4.trans ((hm _ (by decide) (by decide)).trans n2), (a4 _ (all_cell (by decide))).trans ((hm _ (by decide) (by decide)).trans f2'),
      (a4 _ (all_cell (by decide))).trans ((hm _ (by decide) (by decide)).trans z2),
      .post _ _ _ s1 m2 bx p hit a4, a.did m s1 m2 p hit a4⟩
    · exact (s4 i hi).trans ((hm i (saved_out i hi).1.1 (saved_out i hi).2).trans (sv2 i hi))
    · have f := coin_foe i hi
      rw [a4 i (all_cell (foe_cell f)), hm i (foe_out i f).1 (foe_out i f).2, co2 i hi]; exact co i hi
    · refine H.same fun i hi => ?_
      have f := foe_kept i hi
      rw [a4 i (all_cell (foe_cell f)), hm i (foe_out i f).1 (foe_out i f).2, hd2 i hi]
    · exact (t4 i hi).trans ((hm i (time_out i hi).1 (time_out i hi).2.2.1).trans (t2 i hi))
  · have f2 : Fall.Falls c2.p.ram := by
      have g : Fall.Falls (moveRam c1.p.ram) := by
        rw [Stride.moveRam_eq]
        exact move_falls' (s1.same.dry (mem_dry m).1) (a.falls s1.same) (by rw [eng.1]; decide)
      exact g.congr fun i hi => ag i (by revert i; decide)
    refine (Thru.drop (E c2 h2 k2 (stS.same fun d hd => sm _ (steer_out d hd).1 (steer_out d hd).2) f2 p (a.where m s1.same m2))).mono fun c4 ⟨h4, b, s4, w⟩ =>
      .inr ⟨h4, b, fun i hi => (s4 i hi).trans (sv2 i hi), fun co => w.coins fun i hi => by rw [co2 i hi]; exact co i hi, fun n H => w.herd n (H.same hd2),
        fun i hi => (w.time i hi).trans (t2 i hi),
        (w.calm _ (by simp)).trans n2, (w.calm _ (by simp)).trans f2', (w.calm _ (by simp)).trans z2, .far _ _ s1 m2 bx p w, ?_⟩
    rcases w.does with e | e
    · refine .goes _ _ s1.same e ⟨a.sink m s1.same s1 m2, w.height e, fun one two => ?_⟩
      have far : ¬ NearPole c2.p.ram := fun n => p ⟨n, two⟩
      exact ⟨a.moves m s1.same one, ag, fun n => (far n).elim, fun n => (far n).elim, a.gain m s1.same m2 (w.push e), (w.push e).most⟩
    · exact .leaves e

#print axioms half_way
end Smb.Level.Surface.Steer
