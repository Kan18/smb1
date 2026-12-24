import Smb.Level.Surface.UnitCross
import Smb.Level.Surface.UnitBox
import Smb.Level.Surface.AboveRun
import Smb.Level.Surface.OffPole

/-!
# The first half of a frame by the pole, without the coins and the game time

`Fit8`: what is asked of a state between two frames, as `Able` (`Fit7`: without the map); the lemmas of `Able` again, from it. `cross8` is `to_collision`; `Crossing.post8` (the pole's columns, on the screen),
`Crossing.sky8` (above the screen) and `Crossing.walk8` (short of the pole, while he stays in normal control) go on to the enemies. There he is `At8`: a step of the path with what the
enemies' half asks (`Armed`, `Right`), or the grab, or a pipe or a hole.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Room (lower)
open Smb.Level.Surface.Falling (Collided Downed behindC flying gliding gripping poleJ)
open Smb.Exec.PoleBase (sv)
open Smb.Bound.SpeedLink (hc speedOk)
open Smb.Routine.EnemyBox (at16)

/-- **What is asked of the state besides the class**, but for the map: as `Able`, without the game time, his size and his place. -/
structure Fit7 (r : Ram) : Prop where
  airy : Falling.Airy r
  state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2
  /-- Above the screen `$CE` counts from the row over it, and nothing is asked. -/
  grounded : r 0xB5 = 1 → Grounded r
  speed : speedOk (r 0x57) = true
  edge : Stride.edge (hc r) = true
  world : (hc r).L < 0xFF00
  inside : Inside r
  /-- He is not below the screen, and not as much as 248 pixels above it. -/
  page : r 0xB5 ≤ 1
  top : r 0xB5 = 0 → 9 ≤ r 0xCE

/-- `Fit7` and the map. -/
structure Fit8 (r : Ram) : Prop extends Fit7 r where
  /-- From pixel 3133.5 on, from where a frame can take him to the four columns, the map is there. -/
  map : 802176 ≤ placeR r → Ground r

variable {r s q e : Ram}

/-! ## The lemmas of `Able` -/

private theorem page_of {h h' c c' m m' : UInt8} (k : h ≤ 1) (t : h = 0 → 9 ≤ c) (u : h = 1 → cat c m < 0xB100) (n : Near24 (high24 h c m) (high24 h' c' m')) : h' ≤ 1 := by
  unfold Near24 high24 at n
  unfold cat at u
  bv_decide

section
variable (f : Fit7 r) (m : late.Mem r) (e8 : r 0x0E = 8) (h : Same r s)
include f h

theorem Fit7.falls : Fall.Falls s :=
  ⟨by rw [h 0x9F (by decide), h 0x433 (by decide), h 0x70A (by decide)]; exact f.airy.speed, by rw [h 0x1D (by decide)]; exact f.state⟩
theorem Fit7.air : Falling.Airy s := f.airy.keeps (fun i hi => h i (by revert i; decide)) (.inl (h _ (by decide)))
theorem Fit7.ground (one : s 0xB5 = 1) : Grounded s := by
  have g := f.grounded ((h _ (by decide)).symm.trans one)
  have e := h.airOf
  exact ⟨by rw [h 0x1D (by decide), e]; exact g.air, by rw [h 0x1D (by decide), e]; exact g.floor⟩

include m
theorem Fit7.steady (z : r 0x70B = 0) : Steady s :=
  ⟨(f.falls h).state, Fall.walks (h.dry (mem_dry m).1) (f.falls h) ((h _ (by decide)).trans z)⟩
theorem Fit7.gain (mv : Moved s q) (p : Pushes q e) : placeR e ≤ placeR s + 640 :=
  p.gain (h.dry (mem_dry m).1) (by rw [h _ (by decide)]; exact f.speed) (by rw [h.edge]; exact f.edge) (by rw [h.left]; exact f.world) (h.inside f.inside) mv.agree
theorem Fit7.moved (mv : Moved s q) : placeR r ≤ placeR q + 640 ∧ placeR q ≤ placeR r + 640 := by
  have sp : speedOk (s 0x57) = true := by rw [h _ (by decide)]; exact f.speed
  have p := (place_move (h.dry (mem_dry m).1).spring sp (by rw [h.edge]; exact f.edge) (by rw [h.left]; exact f.world) (h.inside f.inside)).2.1
  have p' : placeR q = _ := (place_same fun i hi => mv.agree i (path_mcell i hi)).trans p
  have b := (sv_16 _ (Stride.speed_ok (r := s) sp)).2.1
  have e : placeR s = placeR r := congrArg Foot.p h.foot
  omega

include e8
theorem Fit7.moves (one : s 0xB5 = 1) : Moves s where
  dry := h.dry (mem_dry m).1
  engine := (h _ (by decide)).trans e8
  one := one
  land := by rw [h _ (by decide), (mem_dry m).2]; decide
  falls := f.falls h
  row z := ((f.air h).row z).1
  speed := by rw [h _ (by decide)]; exact f.speed
  edge := by rw [h.edge]; exact f.edge
  world := by rw [h.left]; exact f.world
  inside := h.inside f.inside

/-- A frame does not take him below the screen. -/
theorem Fit7.low (mv : Moved s q) : q 0xB5 ≤ 1 := by
  have p : s 0xB5 ≤ 1 := by rw [h _ (by decide)]; exact f.page
  have b := page_tall (c := s 0xCE) (m := s 0x416) p
  have n := tall_move (h.dry (mem_dry m).1) ((h _ (by decide)).trans e8) (f.falls h).state (vok_byte (f.falls h).speed) (UInt32.le_trans (by decide) b.1) (UInt32.le_trans b.2 (by decide))
  rw [← show tall q = tall (moveRam s) from tall_congr fun i hi => mv.agree i (by revert i; decide)] at n
  refine page_of p (fun z => ?_) (fun one => ?_) n
  · rw [h 0xCE (by decide)]; exact f.top ((h _ (by decide)).symm.trans z)
  · have g := f.ground h one
    by_cases z : s 0x1D = 0
    · exact g.floor z
    · exact UInt16.lt_trans (g.air z) (by decide)

theorem Fit7.sink (mv : Moved s q) : Sink s q where
  dry := h.dry (mem_dry m).1
  engine := (h _ (by decide)).trans e8
  state := (f.falls h).state
  speed := vok_byte (f.falls h).speed
  move := mv.agree
  page := by rw [h _ (by decide)]; exact f.page
  page' := f.low m e8 h mv

/-- He comes down from above the screen. -/
theorem Fit7.first (mv : Moved s q) (z : s 0xB5 ≠ 1) (one : q 0xB5 = 1) : q 0xCE ≤ 5 := by
  have k := f.sink m e8 h mv
  exact top_low ((byte_two k.page).resolve_right z) one k.step

end

/-- **At the pole's columns the collision is the one that is known.** -/
theorem Fit8.site (f : Fit8 r) (m : late.Mem r) (e8 : r 0x0E = 8) (h : Same r s) (mv : Moved s q) (p : AtPost q) : Site q ∧ Soft4 q := by
  have near : 802176 ≤ placeR s := by
    have q0 : Pushes q q := .inl (Int.le_refl _)
    have := f.gain m h mv q0
    have := p.1.1
    omega
  have e : placeR s = placeR r := congrArg Foot.p h.foot
  obtain ⟨x, x1, x2⟩ := near_px p.1
  have t := mv.site (h.ground (f.map (by omega))) p.2 x x1 x2
  refine ⟨t, ?_⟩
  by_cases one : s 0xB5 = 1
  · exact Soon.soft_of (f.moves m e8 h one) mv.agree p.2 (f.air h) (f.ground h one)
  · have c := f.first m e8 h mv one p.2
    exact ⟨UInt8.le_trans c (by decide), fun x => (u8_absurd (by decide : (5 : UInt8) < 0xB0) (UInt8.le_trans x c)).elim⟩
/-! ## Beside the place of his movement -/

/-- The collision has pushed him by at most a pixel. -/
def By1 (q e : Ram) : Prop := e 0x400 = q 0x400 ∧ (Push.px e = Push.px q ∨ Push.px e + 1 = Push.px q ∨ Push.px e = Push.px q + 1)

theorem By1.low (b : By1 q e) : placeR q ≤ placeR e + 256 := by
  obtain ⟨a, b⟩ := b
  rw [px_place, px_place, a]; omega
theorem By1.still (h : ∀ a ∈ ([0x6D, 0x86, 0x400] : List UInt16), e a = q a) : By1 q e :=
  ⟨h _ (by simp), .inl (by unfold Push.px; rw [h 0x6D (by simp), h 0x86 (by simp)])⟩

/-- The cells of the screen's edges and of a platform's push. -/
def rimmed : List UInt16 := [0x71A, 0x71B, 0x71C, 0x71D, 0x3A1]

/-- **What the rest of a frame leaves of him**: `q` behind his movement, `e` at the enemies or at the end of the frame. -/
structure Held8 (q e : Ram) : Prop where
  seen : ∀ a ∈ rimmed, e a = q a
  speed : e 0x57 = q 0x57 ∨ e 0x57 = 0
  page : e 0xB5 = q 0xB5
  /-- Above the screen there is no collision. -/
  sky : q 0xB5 = 0 → e 0xCE = q 0xCE
  side : By1 q e

theorem Held8.then {e' : Ram} (h : Held8 q e) (a : Alike e e') (s : ∀ i ∈ rimmed, e' i = e i) : Held8 q e' where
  seen i hi := (s i hi).trans (h.seen i hi)
  speed := by rw [a.2 0x57 (by decide)]; exact h.speed
  page := a.1.trans h.page
  sky z := (a.2 0xCE (by decide)).trans (h.sky z)
  side := by
    have b := h.side
    unfold By1 Push.px at *
    rw [a.2 0x400 (by decide), a.2 0x6D (by decide), a.2 0x86 (by decide)]; exact b

theorem hit_speed (t : Site q) (d : Soft4 q) : collided q 0x57 = q 0x57 ∨ collided q 0x57 = 0 := by
  rcases near_of t d with h | h
  · obtain ⟨hd, sd, _, b⟩ := h.behind
    rw [b.v]
    cases polePush (q 0x86) (q 0xCE) (q 0x57) (q 0x9F) (q 0x45) hd sd
    · exact .inl rfl
    · exact .inr rfl
  · exact .inl (above_same h (by decide) (by decide) (by decide))

theorem hit_by1 (t : Site q) (d : Soft4 q) : By1 q (collided q) := by
  rcases near_of t d with h | h
  · obtain ⟨hd, sd, _, b⟩ := h.behind
    have n := x_next t.x1 t.x2
    refine ⟨b.keep 0x400 (by decide), ?_⟩
    unfold Push.px
    rw [b.page, t.page, b.x]
    have := UInt8.le_iff_toNat_le.1 t.x1
    rcases poleX_or (q 0x86) (q 0xCE) (q 0x57) (q 0x9F) (q 0x45) hd sd with e | e | ⟨e, _⟩ <;> rw [e]
    · exact .inl rfl
    · simp only [show (0x40 : UInt8).toNat = 64 from rfl] at this
      right; left; rw [n.2]; omega
    · right; right; rw [n.1]; omega
  · have e (i : UInt16) (h1 : i ≠ 0x490) (h2 : i ≠ 0x9F) (h3 : i ≠ 0x1D) := above_same h h1 h2 h3
    refine .still fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact e _ (by decide) (by decide) (by decide)

private theorem seen_c {p l l0 : UInt16} (w : l0 < 0xFF00) (k : l ≤ l0 + 3) (a : 1 ≤ p - l) (b : p - l ≤ 239) : l ≤ p ∧ p - l ≤ 239 := by bv_decide

/-- The cells his box is made for. -/
def boxed8 : List UInt16 := [0x71A, 0x71B, 0x71C, 0x71D, 0x4AC, 0x4AE]

/-- **He is right of the goombas, with the box of this frame.** -/
theorem Fit8.right (f : Fit8 r) (m : late.Mem r) (h : Same r s) (mv : Moved s q) (bx : Boxed q) (sc : ∀ a ∈ boxed8, e a = q a) (e8 : e 0x0E = 8) (b : By1 q e)
    (lo : 769792 ≤ placeR q) (hi : placeR q < 1048576) : ∃ m, Right m e := by
  have d := h.dry (mem_dry m).1
  have sp : speedOk (s 0x57) = true := by rw [h _ (by decide)]; exact f.speed
  have ed : Stride.edge (hc s) = true := by rw [h.edge]; exact f.edge
  have wo : (hc s).L < 0xFF00 := by rw [h.left]; exact f.world
  obtain ⟨lock, lr, hm⟩ := Stride.hc_move d.spring
  have k := inside_c (hc s) (Stride.speed s) lock lr (Stride.speed_ok sp) ed wo (h.inside f.inside)
  have st := Stride.stride_c (hc s) (Stride.speed s) lock lr 0 (Stride.speed_ok sp) ed wo
  simp only at k st
  rw [← hm] at k st
  obtain ⟨_, _, k1, k2⟩ := k
  obtain ⟨_, st1, st2, _⟩ := st
  have eP : (hc (moveRam s)).P = at16 (q 0x6D) (q 0x86) := by rw [mv.agree 0x6D (by decide), mv.agree 0x86 (by decide)]; rfl
  have eL : (hc (moveRam s)).L = edge16 q := by unfold edge16; rw [mv.agree 0x71A (by decide), mv.agree 0x71C (by decide)]; rfl
  have eR : (hc (moveRam s)).R = at16 (q 0x71B) (q 0x71D) := by rw [mv.agree 0x71B (by decide), mv.agree 0x71D (by decide)]; rfl
  have k1 : 1 ≤ at16 (q 0x6D) (q 0x86) - edge16 q := by rw [← eP, ← eL]; exact k1
  have k2 : at16 (q 0x6D) (q 0x86) - edge16 q ≤ 239 := by rw [← eP, ← eL]; exact k2
  rw [eL] at st2
  have st1 : at16 (q 0x71B) (q 0x71D) = edge16 q + 255 := by
    unfold Stride.edge at st1
    simp only [Bool.and_eq_true, beq_iff_eq] at st1
    rw [← eR, ← eL]; exact st1.1
  have ee : edge16 e = edge16 q := by unfold edge16; rw [sc 0x71A (by decide), sc 0x71C (by decide)]
  have pq : 3007 ≤ Push.px q ∧ Push.px q < 4096 := by
    have := (q 0x400).toNat_lt
    rw [px_place] at lo hi; omega
  have nq : (at16 (q 0x6D) (q 0x86)).toNat = Push.px q := px_at q
  have ne : (at16 (e 0x6D) (e 0x86)).toNat = Push.px e := px_at e
  obtain ⟨_, b⟩ := b
  refine ⟨at16 (q 0x6D) (q 0x86), e8, ⟨?_, ?_, ?_, ?_, ?_⟩, by rw [ne]; omega⟩
  · unfold Boxed HisBox at bx; unfold HisBox
    rw [ee, sc 0x4AC (by decide), sc 0x4AE (by decide)]; exact bx
  · rw [ee]; exact seen_c wo st2 k1 k2
  · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, ne, nq, show (1 : UInt16).toNat = 1 from rfl]; omega
  · rw [ee, sc 0x71B (by decide), sc 0x71D (by decide)]; exact st1
  · rw [UInt16.lt_iff_toNat_lt, nq, show (0x4000 : UInt16).toNat = 16384 from rfl]; omega

/-! ## `$791` -/

theorem armed_of (w : Rested r) (t : e 0x791 = lower (r 0x791)) (d : ∀ k : Foe, k = 0 ∨ k = 1 → Downed k r → Downed k e) : Armed e := by
  rcases w with w | w | ⟨w, a, b⟩
  · left; rw [t, w]; rfl
  · left; rw [t, w]; rfl
  · exact .inr ⟨by rw [t, w]; rfl, d 0 (.inl rfl) a, d 1 (.inr rfl) b⟩

/-! ## At the enemies -/

/-- What the frame from `r` has done to him at the enemies. -/
inductive How8 (r e : Ram) : Prop
  /-- A step of the path. -/
  | goes (s q : Ram) (same : Same r s) (real : Real s q e) (size : e 0x70B = 0) (free : e 0x747 = 0) (small : e 0x756 = 0) (armed : Armed e) (right : ∃ m, Right m e)
      (held : Held8 q e) (low : placeR r ≤ placeR e + 896) (high : placeR e ≤ placeR r + 640)
  /-- He holds the pole, or came down from above the screen in this frame and holds it at the top. -/
  | grabs (s q : Ram) (same : Same r s) (does : e 0x0E = 4) (height : e 0xCE = sideInput q 0xCE) (at_ : Grabs s q ∨ sideInput q 0xCE < 0xA2)
      (kept : ∀ a ∈ ([0x45, 0x400, 0x700] : List UInt16), e a = q a)
  | leaves (does : e 0x0E = 3 ∨ e 0x0E = 6)

structure At8 (n : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top c
  body : Has bodyC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  herd : Herd n n c.p.ram
  turn : c.p.ram 0x09 = r 0x09 + 1
  how : How8 r c.p.ram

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
private theorem two_kept : ∀ a ∈ wholeOf 0 ++ wholeOf 1, a ∈ allKept.held := fun _ ha => List.mem_append_left _ ha

theorem steer_has (e8 : r 0x0E = 8) (z : r 0x70B = 0) (z7 : r 0x747 = 0) : Has stSteer r := fun d hd => by
  simp only [stSteer, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> simp [VS.mem, e8, z, z7]

/-- **From the start of a frame to the collision**, or a paused frame (`to_collision`). -/
theorem cross8 {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : Fit8 c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (z6 : c.p.ram 0x756 = 0) :
    Thru late.spec [] c fun c' => (Halted c.p.ram c' ∧ c'.p.ram 0x09 = c.p.ram 0x09) ∨ ∃ s, Crossing c.p.ram s c' := by
  refine (to_routine_time h hf h2 m (steer_has e8 z z7)).bind fun c1 k => ?_
  rcases k with ⟨k, k9⟩ | ⟨k, kt, k9⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) (.inl ⟨k, k9⟩)
  have s1 : Steered c.p.ram c1.p.ram := ⟨k.same, k.ticks⟩
  have eng : c1.p.ram 0x0E = 8 := (k.same _ (by decide)).trans e8
  have eng7 : c1.p.ram 0x747 = 0 := (k.same _ (by decide)).trans z7
  have stS := steer_has eng ((k.same _ (by decide)).trans z) eng7
  refine (Thru.drop (boxes c1 k.here k.stack eng (f.steady m s1.same z))).mono fun c2 ⟨⟨h2, k2, m2⟩, bx⟩ => .inr ⟨c1.p.ram, ?_⟩
  have sm := m2.same
  exact {
    here := h2, stack := k2, steered := s1, moved := m2, box := bx
    steer := stS.same fun d hd => sm _ (steer_out d hd).1 (steer_out d hd).2
    falls := by
      have g : Fall.Falls (moveRam c1.p.ram) := by
        rw [Stride.moveRam_eq]
        exact move_falls' (s1.same.dry (mem_dry m).1) (f.falls s1.same) (by rw [eng]; decide)
      exact g.congr fun i hi => m2.agree i (by revert i; decide)
    time := fun i hi => (sm i (time_out i hi).1 (time_out i hi).2.1).trans (kt i hi)
    base := fun i hi => (sm i (saved_out i hi).1.1 (saved_out i hi).1.2).trans (k.saved i hi)
    turn := (sm _ (by decide) (by decide)).trans k9
    free := (sm _ (by decide) (by decide)).trans eng7
    small := (sm _ (by decide) (by decide)).trans ((k.same _ (by decide)).trans z6)
    coins := fun i hi => (sm i (out_post i hi).1 (out_post i hi).2).trans (k.same i (foe_cell (coin_foe i hi)))
    held := fun i hi => (sm i (kept_out i hi).1 (kept_out i hi).2).trans (k.same i (foe_cell (foe_kept i hi))) }

section
variable {c d : Plan.Core} {n : Nat}

theorem Crossing.eight (x : Crossing r s c) : c.p.ram 0x0E = 8 ∧ c.p.ram 0x70B = 0 :=
  ⟨by simpa [VS.mem] using x.steer (0x0E, .set [8]) (by simp [stSteer]), by simpa [VS.mem] using x.steer (0x70B, .set [0]) (by simp [stSteer])⟩
theorem Crossing.stomp (x : Crossing r s c) : c.p.ram 0x791 = lower (r 0x791) :=
  (x.moved.same _ (by decide) (by decide)).trans (x.steered.ticks _ (by decide))
theorem Crossing.downed (x : Crossing r s c) {k : Foe} (hk : k = 0 ∨ k = 1) (h : Downed k r) : Downed k c.p.ram :=
  Falling.Untouched.downed hk (fun a ha => x.held a (two_kept a ha)) h

/-- **A step of the path at the enemies**, from what the collision did. -/
theorem Crossing.goes8 (x : Crossing r s c) (f : Fit8 r) (m : late.Mem r) (w : Rested r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936) (e8 : e 0x0E = 8)
    (real : Real s c.p.ram e) (pu : Pushes c.p.ram e) (calm : ∀ a ∈ ([0x70B, 0x747, 0x756, 0x791] : List UInt16), e a = c.p.ram a)
    (dn : ∀ k : Foe, k = 0 ∨ k = 1 → Downed k c.p.ram → Downed k e) (sc : ∀ a ∈ boxed8, e a = c.p.ram a) (hd : Held8 c.p.ram e) : How8 r e := by
  have b := hd.side
  have mo := f.moved m x.steered.same x.moved
  have es : placeR s = placeR r := congrArg Foot.p x.steered.same.foot
  have g := f.gain m x.steered.same x.moved pu
  have l := b.low
  exact .goes s c.p.ram x.steered.same real ((calm _ (by simp)).trans x.eight.2) ((calm _ (by simp)).trans x.free) ((calm _ (by simp)).trans x.small)
    (armed_of w ((calm _ (by simp)).trans x.stomp) fun k hk h => dn k hk (x.downed hk h))
    (f.right m x.steered.same x.moved x.box sc e8 b (by omega) (by omega)) hd (by omega) (by omega)

/-- A step of the path where the pole is not. -/
theorem Crossing.real8 (x : Crossing r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (p : ¬ AtPost c.p.ram) (t : tall e ≤ tall c.p.ram) (pu : Pushes c.p.ram e) :
    Real s c.p.ram e :=
  ⟨f.sink m r8 x.steered.same x.moved, t, fun one two => ⟨f.moves m r8 x.steered.same one, x.moved.agree, fun n => (p ⟨n, two⟩).elim, fun n => (p ⟨n, two⟩).elim,
    f.gain m x.steered.same x.moved pu, pu.most⟩⟩

/-! ### At the pole's columns, on the screen -/

theorem Crossing.post8 (x : Crossing r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936)
    (p : AtPost c.p.ram) : Thru late.spec [] c fun d => At8 n r d ∧ (d.p.ram 0x0E = 8 → Alike (collided c.p.ram) d.p.ram) := by
  have h := x.steered.same
  obtain ⟨si, so⟩ := f.site m r8 h x.moved p
  refine (Thru.drop (the_hit x.here x.stack si so)).bind fun c3 ⟨h3, k3, hit, hm⟩ => ?_
  refine (Thru.drop (from_collision_time h3 k3)).mono fun c4 ⟨h4, b, a4, s4, _, n4⟩ => ?_
  suffices k : How8 r c4.p.ram ∧ (c4.p.ram 0x0E = 8 → Alike (collided c.p.ram) c4.p.ram) from
    ⟨⟨h4, b, fun i hi => ?_, ?_, n4.trans ((hm _ (by decide) (by decide)).trans x.turn), k.1⟩, k.2⟩
  rotate_left 2
  · exact (s4 i hi).trans ((hm i (saved_out i hi).1.1 (saved_out i hi).2).trans (x.base i hi))
  · refine H.same fun i hi => ?_
    have k := foe_kept i hi
    rw [a4 i (all_cell (foe_cell k)), hm i (foe_out i k).1 (foe_out i k).2, x.held i hi]
  · have kc (i : UInt16) (hi : i ∈ cells) : c4.p.ram i = c3.p.ram i := a4 i (all_cell hi)
    have through (i : UInt16) (hi : i ∈ all) (o : i < 0x800 ∧ inRanges hitRanges i = false) : c4.p.ram i = c.p.ram i := (a4 i hi).trans (hm i o.1 o.2)
    have sk := f.sink m r8 h x.moved
    cases hit with
    | free off cc =>
      have al : Alike (collided c.p.ram) c4.p.ram :=
        ⟨(kc _ (by decide)).trans (cc _ (by decide)), fun i hi => (kc i (by revert i; decide)).trans (cc i (mcell_out (path_mcell i hi)))⟩
      have pu : Pushes c.p.ram c4.p.ram := (hit_place si so).same al.2
      have by1 := hit_by1 si so
      refine ⟨?_, fun _ => al⟩
      refine x.goes8 f m w lo hi ?_ ⟨sk, by rw [al.tall]; exact hit_height si so, fun one _ =>
        ⟨f.moves m r8 h one, x.moved.agree, fun _ => si, fun _ => al.2, f.gain m h x.moved pu, pu.most⟩⟩ pu (fun i hi => ?_) (fun k hk g => ?_) (fun i hi => ?_) ?_
      · rw [kc _ (by decide), cc _ (by decide)]
        exact (collided_other c.p.ram (by decide) (by decide) (by decide)).trans si.engine
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact through _ (all_cell (by decide)) (by decide)
        · exact through _ (all_cell (by decide)) (by decide)
        · exact through _ (all_cell (by decide)) (by decide)
        · exact through _ (all_tick (by decide)) (by decide)
      · refine Falling.Untouched.downed hk (fun i hi => ?_) g
        have o := foe_kept i (two_kept i hi)
        exact through i (all_cell (foe_cell o)) (foe_out i o)
      · exact through i (all_cell (by revert i; decide)) (by revert i; decide)
      · have pg : collided c.p.ram 0xB5 = c.p.ram 0xB5 := collided_other c.p.ram (by decide) (by decide) (by decide)
        have hd : Held8 c.p.ram (collided c.p.ram) := ⟨fun i hi => collided_other c.p.ram (by revert i; decide) (by revert i; decide) (by revert i; decide), hit_speed si so, pg,
          fun z => by have := p.2; rw [z] at this; exact absurd this (by decide), by1⟩
        exact hd.then al fun i hi => (kc i (by revert i; decide)).trans (cc i (by revert i; decide))
    | pole on held =>
      obtain ⟨u, v, eu, ev, k⟩ := held
      have e4 : c4.p.ram 0x0E = 4 := by rw [kc _ (by decide), ← ev]; exact k.routine
      refine ⟨?_, fun e8 => absurd (e4.symm.trans e8) (by decide)⟩
      refine .grabs s c.p.ram h (by rw [kc _ (by decide), ← ev]; exact k.routine) (by rw [kc _ (by decide), ← ev, k.height, eu]) ?_
        fun a ha => by rw [kc a (by revert a; decide), ← ev, k.kept a (by revert a; decide) (by revert a; decide), eu]
      by_cases one : s 0xB5 = 1
      · exact .inl ⟨sk, f.moves m r8 h, f.air h, f.ground h one, si, on⟩
      · have ce := f.first m r8 h x.moved one p.2
        rcases near_of si so with a | a
        · exact (u8_absurd (UInt8.lt_of_le_of_lt ce (by decide)) a.y1).elim
        · exact .inr (UInt8.lt_trans a.beside.y (by decide))

/-! ### Above the screen -/

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ rimmed ++
    [0x57, 0x0E, 0xB5, 0xCE, 0x416, 0x6D, 0x86, 0x400, 0x09, 0x70B, 0x747, 0x756, 0x791]).all fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

theorem Crossing.sky8 (x : Crossing r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936)
    (z : c.p.ram 0xB5 = 0) : Thru late.spec V c fun d => At8 n r d ∧ d.p.ram 0xB5 = c.p.ram 0xB5 := by
  have b := behind_of x.stack x.steer
  have kc : Has skyC c.p.ram := fun d hd => by
    simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, z]
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
  refine (sky_run x.here kc).mono fun d ⟨h', s', _⟩ => ?_
  have e := clear_of s' sky_out
  have still : ∀ a ∈ ([0x6D, 0x86, 0x400] : List UInt16), d.p.ram a = c.p.ram a := fun a ha => e a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp)
  have by1 := By1.still still
  have pu : Pushes c.p.ram d.p.ram := .inl (by unfold placeR; rw [still 0x6D (by simp), still 0x86 (by simp), still 0x400 (by simp)]; exact Int.le_refl _)
  have t : tall d.p.ram ≤ tall c.p.ram := by unfold tall; rw [e 0xB5 (by simp), e 0xCE (by simp), e 0x416 (by simp)]; exact UInt32.le_refl _
  have off : ¬ AtPost c.p.ram := fun p => by have := p.2; rw [z] at this; exact absurd this (by decide)
  refine ⟨⟨h', fun (y : UInt16 × VS) hy => ?_, fun a ha => (e a (by simp [ha])).trans (x.base a ha), H.same fun a ha => (e a (by simp [ha])).trans (x.held a ha),
    (e _ (by simp)).trans x.turn, x.goes8 f m w lo hi ((e _ (by simp)).trans x.eight.1) (x.real8 f m r8 off t pu) pu (fun a ha => e a ?_) (fun k hk g => ?_) (fun a ha => e a (by simp [ha]))
      ⟨fun a ha => e a (by simp [ha]), .inl (e _ (by simp)), e _ (by simp), fun _ => e _ (by simp), by1⟩⟩, e _ (by simp)⟩
  · rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem hy))))))]
    exact b y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl <;> simp
  · exact Falling.Untouched.downed hk (fun a ha => e a (by simp [two_kept a ha])) g

/-! ### Short of the pole -/

private theorem two_front : ∀ j ∈ Falling.collides.dropLast, j.1 = .opt ∧ j.2.2 = flying ∧ ∀ x y, j.2.1.eff x y → ∀ a ∈ ([0x70B, 0x791] : List UInt16), y a = x a := by
  have mark (x y : Ram) (e : y = x) : ∀ a ∈ ([0x70B, 0x791] : List UInt16), y a = x a := fun _ _ => by rw [e]
  have did {fams : List Family} (c : (fams.all fun F => ([0x70B, 0x791] : List UInt16).all fun a => decide (a < 0x800) && !inRanges F.writes a) = true) (x y : Ram) (d : Did fams x y) :
      ∀ a ∈ ([0x70B, 0x791] : List UInt16), y a = x a := by
    obtain ⟨F, hF, _, _, _, _, same⟩ := d
    exact clear_of same (List.all_eq_true.1 c F hF)
  intro j hj
  simp only [Falling.collides, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, mark⟩
  · exact ⟨rfl, rfl, did (fams := Falling.upFam Falling.one9F 1) (by native_decide)⟩
  · exact ⟨rfl, rfl, mark⟩
  · exact ⟨rfl, rfl, did (fams := Falling.upFam Falling.blockW 0) (by native_decide)⟩
  · exact ⟨rfl, rfl, did (fams := Falling.upFam Falling.one9F 0xFE) (by native_decide)⟩
  · exact ⟨rfl, rfl, did (fams := latePower) (by native_decide)⟩
  · exact ⟨rfl, rfl, mark⟩
  · exact ⟨rfl, rfl, did (fams := Falling.landFam) (by native_decide)⟩
  · exact ⟨rfl, rfl, mark⟩
  · exact ⟨rfl, rfl, fun x y e a ha => (show Push.Pushed x y from e).1 a (by revert a; decide)⟩
  · exact ⟨rfl, rfl, mark⟩

/-- `trip_fast` for `$70B` and `$791`. -/
private theorem trip_two : ∀ {js : List (Station late)} {r r' : Ram}, (∀ j ∈ js, j.1 = .opt ∧ j.2.2 = flying ∧ ∀ x y, j.2.1.eff x y → ∀ a ∈ ([0x70B, 0x791] : List UInt16), y a = x a) →
    Trip false true flying (effs2 (js ++ [(.opt, poleJ, gripping)])) r r' → (∀ a ∈ ([0x70B, 0x791] : List UInt16), r' a = r a) ∨ r' 0x0E = 4
  | [], r, r', _, t => by
    rcases Trip.opt t with t | ⟨a, b, s, e, t⟩
    · exact .inl (Falling.still_cells t.2 (by native_decide))
    · right
      obtain ⟨F, hF, q, hq, _, ⟨l, hl, k⟩, _⟩ : Did Falling.poleFam a b := e
      obtain rfl := List.mem_singleton.1 hF
      obtain rfl := List.mem_singleton.1 hq
      obtain rfl := List.mem_singleton.1 hl
      rw [t.2.1 0x0E List.mem_cons_self]
      simpa [VS.mem] using k (0x0E, .set [4]) (List.mem_singleton.2 rfl)
  | j :: js, r, r', h, t => by
    obtain ⟨o, m, ef⟩ := h j List.mem_cons_self
    have rest := fun i hi => h i (List.mem_cons_of_mem _ hi)
    rcases t with ⟨_, t⟩ | ⟨g, _⟩ | ⟨a, b, s, e, t⟩
    · exact trip_two rest t
    · rw [o] at g; cases g
    · have t : Trip false true j.2.2 (effs2 (js ++ [(.opt, poleJ, gripping)])) b r' := t
      rw [m] at t
      exact (trip_two rest t).imp_left fun k i hi => ((k i hi).trans (ef a b e i hi)).trans (Falling.still_cells s (l := [0x70B, 0x791]) (by native_decide) i hi)

theorem Collided.two (h : Collided q e) (e8 : e 0x0E = 8) : ∀ a ∈ ([0x70B, 0x791] : List UInt16), e a = q a := by
  obtain ⟨d, t, s⟩ := h
  have d8 : d 0x0E = 8 := by
    rcases glide_mode s with g | g
    · exact g.symm.trans e8
    · rw [e8] at g; exact absurd g (by decide)
  rcases trip_two (js := Falling.collides.dropLast) two_front t with k | k
  · exact fun a ha => (Falling.still_cells s (l := [0x70B, 0x791]) (by native_decide) a ha).trans (k a ha)
  · rw [d8] at k; exact absurd k (by decide)

theorem aside_speed (h : Falling.Aside q e) : e 0x57 = q 0x57 ∨ e 0x57 = 0 := by
  rcases h with h | ⟨a, b, h1, h2, h3⟩
  · exact .inl (h _ (by decide))
  · rw [h3 0x57 (by decide)]
    rcases h2.2 with ⟨k, _⟩ | ⟨k, _⟩
    · exact .inl (k.trans (h1 _ (by decide)))
    · exact .inr k

theorem aside_plat (h : Falling.Aside q e) : e 0x3A1 = q 0x3A1 := by
  rcases h with h | ⟨a, b, h1, h2, h3⟩
  · exact h _ (by decide)
  · exact (h3 _ (by decide)).trans ((h2.1 _ (by decide)).trans (h1 _ (by decide)))
private theorem rim_fast : ∀ i ∈ rimmed, i = 0x3A1 ∨ i ∈ fast := by decide

/-- **Short of the pole, while he stays in normal control.** -/
theorem Crossing.walk8 (x : Crossing r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936)
    (p : Short c.p.ram) (nz : c.p.ram 0xB5 ≠ 0) (C : Collided c.p.ram e) (e8 : e 0x0E = 8) : How8 r e := by
  have hq : placeR c.p.ram < 819200 := by have := p.2; omega
  have k := Collided.fast C e8
  have k2 := Collided.two C e8
  have lw := (Collided.beside C e8).1
  obtain ⟨a, b⟩ := aside_px (Collided.beside C e8).2 p.1 hq
  have pu : Pushes c.p.ram e := by
    unfold Pushes
    rw [px_place, px_place, a]
    rcases b with b | b | ⟨b, v⟩
    · left; omega
    · left; omega
    · exact .inr ⟨v, by omega⟩
  have off : ¬ AtPost c.p.ram := fun k => by have := k.1.1; have := p.2; omega
  refine x.goes8 f m w lo hi e8 (x.real8 f m r8 off (lower_tall lw) pu) pu (fun i hi => ?_) (fun j hj g => (Falling.Collided.untouched C).downed hj g)
    (fun i hi => k i (by revert i; decide))
    ⟨fun i hi => (rim_fast i hi).elim (fun h => h ▸ aside_plat (Collided.beside C e8).2) (k i), aside_speed (Collided.beside C e8).2, lw.1, fun z => (nz z).elim, a, b.imp id (.imp id fun k => k.1)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact k2 _ (by simp)
  · exact k _ (by decide)
  · exact k _ (by decide)
  · exact k2 _ (by simp)
end

#print axioms cross8
#print axioms Crossing.post8
#print axioms Crossing.sky8
#print axioms Crossing.walk8
end Smb.Level.Surface.Steer
