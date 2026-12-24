import Smb.Level.Surface.EdgeArc

/-!
# What a frame of normal control does, without his footing

`FitP` is `FitW` with less asked of his height: he is not in the floor by a pixel or more (`floor`), instead of `Grounded`. It holds of who is in control again with a jump that waits (`Soon.Primed`), who is at `$B0` with `$1D` = 1.
The lemmas are those of `EdgeWay.lean` and `EdgeArc.lean` with it; none of them needs more.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Room (lower)
open Smb.Level.Surface.Round (Sane)
open Smb.Bound.SpeedLink (hc speedOk)
open Smb.Bound.SpeedPlay (mvC scC)
open Smb.Bound.Opening33 (X readX stopped)

variable {r r' s q e : Ram}

/-- `FitW` with `floor` for `grounded`. -/
structure FitP (r : Ram) : Prop where
  airy : Falling.Airy r
  state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2
  floor : r 0xB5 = 1 → (airOf r).p < 0xB100
  speed : speedOk (r 0x57) = true
  edge : Stride.edge (hc r) = true
  world : (hc r).L < 0xFF00
  low : 16 ≤ (hc r).L.toNat
  shown : Stride.shown (hc r) = true
  read : Wide.Read r
  page : r 0xB5 ≤ 1
  top : r 0xB5 = 0 → 9 ≤ r 0xCE

/-- **From what everybody keeps** (`Whole`), with his footing and his height. -/
theorem FitP.of_whole {p : Nat} (W : Wide.Whole p r) (hp : p ≤ 65000) (airy : Falling.Airy r) (floor : r 0xB5 = 1 → (airOf r).p < 0xB100) (page : r 0xB5 ≤ 1)
    (top : r 0xB5 = 0 → 9 ≤ r 0xCE) : FitP r := by
  have l := W.low; have u := W.high
  have s := W.hale.firm.shown
  exact ⟨airy, W.hale.firm.falls.state, floor, W.hale.firm.speed, W.hale.firm.edge, UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega), by omega, s,
    W.seen.read s (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega), page, top⟩

theorem FitP.dist (f : FitP r) : -1 ≤ Wide.dist r ∧ Wide.dist r ≤ 240 := by
  have d := Wide.dist_shown f.shown (UInt16.lt_trans f.world (by decide)) f.low
  exact ⟨d.1, d.2.1⟩

private theorem page_wide {h h' c c' m m' : UInt8} (k : h ≤ 1) (t : h = 0 → 9 ≤ c) (u : h = 1 → cat c m < 0xB100) (n : Near24 (high24 h c m) (high24 h' c' m')) : h' ≤ 1 := by
  unfold Near24 high24 at n
  unfold cat at u
  bv_decide

section
variable (f : FitP r) (m : late.Mem r) (h : Same r s)
include f h

theorem FitP.falls : Fall.Falls s :=
  ⟨by rw [h 0x9F (by decide), h 0x433 (by decide), h 0x70A (by decide)]; exact f.airy.speed, by rw [h 0x1D (by decide)]; exact f.state⟩
theorem FitP.air : Falling.Airy s := f.airy.keeps (fun i hi => h i (by revert i; decide)) (.inl (h _ (by decide)))
include m
theorem FitP.steady (z : r 0x70B = 0) : Steady s :=
  ⟨(f.falls h).state, Fall.walks (h.dry (mem_dry m).1) (f.falls h) ((h _ (by decide)).trans z)⟩

/-- **What is asked of him up and down**, on the screen. -/
theorem FitP.strolls (e8 : r 0x0E = 8) (one : s 0xB5 = 1) : Strolls s where
  dry := h.dry (mem_dry m).1
  engine := (h _ (by decide)).trans e8
  one := one
  land := by rw [h _ (by decide), (mem_dry m).2]; decide
  falls := f.falls h
  row z := ((f.air h).row z).1
  speed := by rw [h _ (by decide)]; exact f.speed

theorem FitP.sane (e8 : r 0x0E = 8) (mv : Moved s q) (k : Sane (readX s)) : Sane (readX q) :=
  sane_wide ((h _ (by decide)).trans e8) (by rw [h _ (by decide), (mem_dry m).2]; decide) (h.dry (mem_dry m).1).spring (by rw [h _ (by decide)]; exact f.speed) mv.agree k

/-- A frame does not take him below the screen. -/
theorem FitP.low_page (e8 : r 0x0E = 8) (mv : Moved s q) : q 0xB5 ≤ 1 := by
  have p : s 0xB5 ≤ 1 := by rw [h _ (by decide)]; exact f.page
  have b := page_tall (c := s 0xCE) (m := s 0x416) p
  have n := tall_move (h.dry (mem_dry m).1) ((h _ (by decide)).trans e8) (f.falls h).state (vok_byte (f.falls h).speed) (UInt32.le_trans (by decide) b.1) (UInt32.le_trans b.2 (by decide))
  rw [← show tall q = tall (moveRam s) from tall_congr fun i hi => mv.agree i (by revert i; decide)] at n
  refine page_wide p (fun z => ?_) (fun one => ?_) n
  · rw [h 0xCE (by decide)]; exact f.top ((h _ (by decide)).symm.trans z)
  · have e := h.airOf
    show (airOf s).p < 0xB100
    rw [e]; exact f.floor ((h _ (by decide)).symm.trans one)

theorem FitP.sink (e8 : r 0x0E = 8) (mv : Moved s q) : Sink s q where
  dry := h.dry (mem_dry m).1
  engine := (h _ (by decide)).trans e8
  state := (f.falls h).state
  speed := vok_byte (f.falls h).speed
  move := mv.agree
  page := by rw [h _ (by decide)]; exact f.page
  page' := f.low_page m h e8 mv

end

section
variable (f : FitP r) (m : late.Mem r) (z : r 0x70B = 0) (st : Steered r s) (mv : Moved s q)
include f m z st mv

/-- **His routine**, anywhere on the screen. -/
theorem FitP.ran : Wide.Ran s q := by
  have h := st.same
  obtain ⟨e1, e2, _⟩ := h.dist
  have S : Play.Steer s := ⟨(h _ (by decide)).trans z, by rw [h.edge]; exact f.edge, by rw [h.hc]; exact f.shown, by rw [h _ (by decide)]; exact f.speed, f.falls h⟩
  refine Wide.routine_whole ⟨mv.same, h.dry (mem_dry m).1, fun _ => mv.agree⟩ S (by rw [e2]; exact f.world) (by rw [e2]; exact f.low) fun t => ?_
  rw [h 0x755 (by decide), e1]
  refine f.read.resolve_left fun k => ?_
  rw [st.ticks _ (by decide)] at t
  have ne : r 0x785 ≠ 0 := fun e => by rw [e] at k; exact absurd k (by decide)
  have := Wide.lower_nat ne
  rw [t] at this
  simp only [show (0 : UInt8).toNat = 0 from rfl] at this
  omega

/-- He is moved by at most 640 to either side, and is on the screen then. -/
theorem FitP.moved : placeR r ≤ placeR q + 640 ∧ placeR q ≤ placeR r + 640 := by
  have R := f.ran m z st mv
  have a := R.left; have b := R.right
  rw [st.same.dist.2.2] at a b
  exact ⟨a, b⟩
/-- He is not left of the screen behind it. -/
theorem FitP.right_of : 256 * ((hc r).L.toNat : Int) ≤ placeR q := by
  have R := f.ran m z st mv
  have a := R.edge.1; have b := R.shown.1
  rw [st.same.dist.2.1] at a
  have := Wide.place_px q
  omega

/-- **With the push of a wall.** -/
theorem FitP.gain (p : Pushes q e) : placeR e ≤ placeR r + 640 ∨ Rimmed r e := by
  have R := f.ran m z st mv
  have a := R.right; have b := R.moves; have c := R.slow
  obtain ⟨d1, d2, d3⟩ := st.same.dist
  rw [d3] at a c; rw [d2] at b
  rcases p with p | ⟨v, p⟩
  · exact .inl (by omega)
  rcases c v with c | c
  · have k1 := Wide.place_px q; have k2 := Wide.place_px r
    rcases (by omega : placeR e ≤ placeR r + 640 ∨ Wide.dist r < 0) with g | g
    · exact .inl g
    refine .inr ⟨by have := f.dist.1; omega, ?_⟩
    have e1 : Wide.dist q = Push.px q - (hc q).L.toNat := rfl
    have e2 : Wide.dist r = Push.px r - (hc r).L.toNat := rfl
    have := f.dist.1; have := (e 0x400).toNat_lt; have := (q 0x400).toNat_lt
    rw [px_place, px_place] at p
    omega
  · exact .inl (by omega)
end

end Smb.Level.Surface.Steer

namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Steer Smb.Level.Fall Smb.Level.Surface.Soon Smb.Level.Surface.Skies
open Smb.Level.Surface.Falling (Collided Downed)
open Smb.Level.Room (lower)
open Smb.Bound.SpeedLink (hc speedOk)
open Smb.Routine.EnemyBox (at16)
set_option maxRecDepth 12000

variable {r r' s q e : Ram} {c d : Plan.Core} {n : Nat}

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ Steer.foes := by
  have : (allKept.held.all fun i => Steer.foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem kept_out : ∀ i ∈ allKept.held, i < 0x800 ∧ inRanges moveRanges i = false := by
  have : (allKept.held.all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges moveRanges a = false := by decide

/-- **From the start of a frame to the collision**, or a paused frame: `hill_stride` anywhere on the screen, with any cells of the map that a frame leaves alone. -/
theorem stride_primed {l : List UInt16} (F : Follows l) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : FitP c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) :
    Thru late.spec [] c fun c' => Halted c.p.ram c' ∨ ∃ s, Strides c.p.ram s c' ∧ (∀ a ∈ l, c'.p.ram a = c.p.ram a) ∧ Unseen c'.p.ram := by
  refine (to_routine_with F h hf h2 m (steer_has e8 z z7)).bind fun c1 k => ?_
  rcases k with ⟨k, _, _⟩ | ⟨k, _, k9, kl⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) (.inl k)
  have sm : Same c.p.ram c1.p.ram := k.same
  have eng : c1.p.ram 0x0E = 8 := (sm _ (by decide)).trans e8
  have st := steer_has eng ((sm _ (by decide)).trans z) ((sm _ (by decide)).trans z7)
  refine (Thru.drop (boxes_off k.here k.stack eng (f.steady m sm z))).mono fun c2 ⟨⟨⟨h', k2, m2⟩, bx⟩, un⟩ => .inr ⟨c1.p.ram, ?_, fun a ha => ?_, un⟩
  · exact {
      here := h', stack := k2, steered := ⟨sm, k.ticks⟩, moved := m2, box := bx
      steer := st.same fun d hd => by
        simp only [stSteer, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> exact m2.same _ (by decide) (by decide)
      base := fun i hi => (m2.same i (saved_out i hi).1 (saved_out i hi).2).trans (k.saved i hi)
      held := fun i hi => (m2.same i (kept_out i hi).1 (kept_out i hi).2).trans (sm i (foe_cell (foe_kept i hi)))
      falls := by
        have g : Fall.Falls (moveRam c1.p.ram) := by
          rw [Stride.moveRam_eq]
          exact move_falls' (sm.dry (mem_dry m).1) (f.falls sm) (by rw [eng]; decide)
        exact g.congr fun i hi => m2.agree i (by revert i; decide)
      turn := (m2.same _ (by decide) (by decide)).trans k9
      free := (m2.same _ (by decide) (by decide)).trans ((sm _ (by decide)).trans z7) }
  · have o := F.clear a ha
    exact (m2.same a o.1 o.2.2.1).trans (kl a ha)

/-- `clear_of_place` anywhere on the screen. -/
theorem clear_primed (f : FitP r) (m : late.Mem r) (z : r 0x70B = 0) (st : Steered r s) (mv : Steer.Moved s q) (bx : Boxed q) (sc : ∀ a ∈ boxed8, e a = q a) (e8 : e 0x0E = 8) (b : By1 q e)
    (lo : 256 ≤ placeR q) (hi : placeR q < 1048576) (far : 5612 + n ≤ 2 * Push.px e) : ∃ m, Clear n m e := by
  have h := st.same
  have R := f.ran m z st mv
  have ed : Stride.edge (hc s) = true := by rw [h.edge]; exact f.edge
  have wo : (hc s).L < 0xFF00 := by rw [h.left]; exact f.world
  have sp : speedOk (s 0x57) = true := by rw [h _ (by decide)]; exact f.speed
  obtain ⟨lock, lr, hm⟩ := Stride.hc_move (h.dry (mem_dry m).1).spring
  have st := Stride.stride_c (hc s) (Stride.speed s) lock lr 0 (Stride.speed_ok sp) ed wo
  simp only at st
  rw [← hm] at st
  obtain ⟨_, st1, _, _⟩ := st
  have eL : (hc (moveRam s)).L = edge16 q := by unfold edge16; rw [mv.agree 0x71A (by decide), mv.agree 0x71C (by decide)]; rfl
  have eR : (hc (moveRam s)).R = at16 (q 0x71B) (q 0x71D) := by rw [mv.agree 0x71B (by decide), mv.agree 0x71D (by decide)]; rfl
  have st1 : at16 (q 0x71B) (q 0x71D) = edge16 q + 255 := by
    unfold Stride.edge at st1
    simp only [Bool.and_eq_true, beq_iff_eq] at st1
    rw [← eR, ← eL]; exact st1.1
  have ee : edge16 e = edge16 q := by unfold edge16; rw [sc 0x71A (by decide), sc 0x71C (by decide)]
  have pq : 1 ≤ Push.px q ∧ Push.px q < 4096 := by
    have := (q 0x400).toNat_lt
    rw [px_place] at lo hi; omega
  have nq : (at16 (q 0x6D) (q 0x86)).toNat = Push.px q := px_at q
  have ne : (at16 (e 0x6D) (e 0x86)).toNat = Push.px e := px_at e
  have dq : Wide.dist q = (Push.px q : Int) - (edge16 q).toNat := rfl
  have sh := R.shown
  rw [dq] at sh
  obtain ⟨_, b⟩ := b
  refine ⟨at16 (q 0x6D) (q 0x86), e8, ⟨?_, ?_, ?_, ?_, ?_⟩, by rw [ne]; exact far⟩
  · unfold Boxed HisBox at bx; unfold HisBox
    rw [ee, sc 0x4AC (by decide), sc 0x4AE (by decide)]; exact bx
  · rw [ee]
    have l : edge16 q ≤ at16 (q 0x6D) (q 0x86) := UInt16.le_iff_toNat_le.2 (by rw [nq]; omega)
    refine ⟨l, UInt16.le_iff_toNat_le.2 ?_⟩
    rw [UInt16.toNat_sub_of_le _ _ l, nq]; show _ ≤ 239; omega
  · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, ne, nq, show (1 : UInt16).toNat = 1 from rfl]; omega
  · rw [ee, sc 0x71B (by decide), sc 0x71D (by decide)]; exact st1
  · rw [UInt16.lt_iff_toNat_lt, nq, show (0x4000 : UInt16).toNat = 16384 from rfl]; omega

#print axioms stride_primed
#print axioms clear_primed
end Smb.Level.Surface.Arcs
