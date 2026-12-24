import Smb.Level.Surface.MidScreen
import Smb.Level.Surface.RoverStep
import Smb.Level.Surface.WideWhole

/-!
# The first half of a frame, also at the screen's edges

`FitW`: `Fit7` with "on the screen" for `Inside`: his distance `Wide.dist` from the screen's left edge is -1 to 240, and `$755` is it but for 4 pixels, unless a push has just taken place
(`Wide.Read`). `Whole` gives both (`FitW.of_whole`), and `Fit7` gives the first (`Fit7.wide`).

The lemmas of `Fit7` again. `FitW.ran`: his routine moves him by at most 640, and no further than the screen's edges; there his speed is 0, unless he holds the other way. Two are different from `Fit7`:

* `FitW.strolls` for `Fit7.moves`: up and down, he does as between the edges.
* `FitW.gain`: with the push of a wall he gains at most 640, or he was a pixel left of the screen, and is at most 2 pixels further (`Rimmed`): the edge takes him along by a pixel, and the wall by another.

`stride_wide`: from the start of a frame to the collision, as `stride_with`.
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

/-- **What is asked of the state besides the class**, anywhere on the screen. -/
structure FitW (r : Ram) : Prop where
  airy : Falling.Airy r
  state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2
  /-- Above the screen `$CE` counts from the row over it, and nothing is asked. -/
  grounded : r 0xB5 = 1 → Grounded r
  speed : speedOk (r 0x57) = true
  edge : Stride.edge (hc r) = true
  world : (hc r).L < 0xFF00
  low : 16 ≤ (hc r).L.toNat
  /-- At most a pixel left of the screen, and 240 from its left edge. -/
  shown : Stride.shown (hc r) = true
  /-- `$755` is at most 4 pixels off, or a push has just taken place. -/
  read : Wide.Read r
  /-- He is not below the screen, and not as much as 248 pixels above it. -/
  page : r 0xB5 ≤ 1
  top : r 0xB5 = 0 → 9 ≤ r 0xCE

theorem Fit7.wide (f : Fit7 r) (low : 16 ≤ (hc r).L.toNat) (read : Wide.Read r) : FitW r :=
  { f with
    low := low, read := read
    shown := by
      have i := f.inside
      unfold Inside at i; unfold Stride.shown
      generalize (hc r).D = d at i
      exact decide_eq_true (by bv_decide) }

/-- **From what everybody keeps** (`Whole`), with his footing and his height. -/
theorem FitW.of_whole {p : Nat} (W : Wide.Whole p r) (hp : p ≤ 65000) (airy : Falling.Airy r) (grounded : r 0xB5 = 1 → Grounded r) (page : r 0xB5 ≤ 1)
    (top : r 0xB5 = 0 → 9 ≤ r 0xCE) : FitW r := by
  have l := W.low; have u := W.high
  have s := W.hale.firm.shown
  exact ⟨airy, W.hale.firm.falls.state, grounded, W.hale.firm.speed, W.hale.firm.edge, UInt16.lt_iff_toNat_lt.2 (by show _ < 65280; omega), by omega, s,
    W.seen.read s (UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)) (by omega), page, top⟩

theorem FitW.dist (f : FitW r) : -1 ≤ Wide.dist r ∧ Wide.dist r ≤ 240 := by
  have d := Wide.dist_shown f.shown (UInt16.lt_trans f.world (by decide)) f.low
  exact ⟨d.1, d.2.1⟩

theorem Same.dist (h : Same r s) : Wide.dist s = Wide.dist r ∧ (Smb.Bound.SpeedLink.hc s).L = (Smb.Bound.SpeedLink.hc r).L ∧ placeR s = placeR r :=
  Wide.dist_same fun a ha => h a (by revert a; decide)

private theorem page_wide {h h' c c' m m' : UInt8} (k : h ≤ 1) (t : h = 0 → 9 ≤ c) (u : h = 1 → cat c m < 0xB100) (n : Near24 (high24 h c m) (high24 h' c' m')) : h' ≤ 1 := by
  unfold Near24 high24 at n
  unfold cat at u
  bv_decide

/-- **The edge and a wall take him along**: he was a pixel left of the screen, and is at most 2 pixels further. -/
def Rimmed (r e : Ram) : Prop := Wide.dist r = -1 ∧ Push.px e ≤ Push.px r + 2
theorem Rimmed.most (h : Rimmed r e) : placeR e ≤ placeR r + 767 := by
  have h := h.2; have := (e 0x400).toNat_lt; rw [px_place, px_place]; omega

/-- His speed behind the routine is what the routine makes it, or the screen's edge has taken it. -/
theorem speed_move (spring : s 0x70E = 0) : moveRam s 0x57 = Stride.speed s ∨ moveRam s 0x57 = 0 := by
  obtain ⟨lock, lr, hm⟩ := Stride.hc_move spring
  have e : moveRam s 0x57 = (hc (moveRam s)).spd := rfl
  rw [e, hm]; exact scC_spd (mvC (hc s) (Stride.speed s)) lock lr

/-- `sane_moved` anywhere on the screen. -/
theorem sane_wide (e8 : s 0x0E = 8) (land : s 0x74E ≠ 0) (spring : s 0x70E = 0) (sp : speedOk (s 0x57) = true) (mv : AgreeM q (moveRam s)) (h : Sane (readX s)) : Sane (readX q) := by
  have e : readX q = readX (moveRam s) := congrArg Foot.x (congrArg Spot.foot (spot_congr fun i hi => mv i (path_mcell i hi)))
  obtain ⟨_, c74E, c0E, _, c0A, c0C, cg, _⟩ := source_cells s e8
  have step := Smb.Bound.Opening33.read_raw (Smb.Bound.Opening33.source s)
  rw [Stride.source_x, c0E, e8] at step
  have k : Sane (stopped (readX (Smb.Bound.Opening33.raw (Smb.Bound.Opening33.source s))) (Stride.speed s)) :=
    Unit.Sane.paced (p := 0) (p' := 0) h (.inr ⟨_, _, _, _, _, _, _, _, by rw [c74E]; exact land, fun h0 => ⟨(cg h0).2, c0A⟩, fun _ => c0C, step, Stride.speed_ok sp, .inl rfl, rfl, Nat.zero_le _⟩)
  rw [e, Stride.x_move]
  rcases speed_move spring with v | v <;> rw [v]
  · exact k
  · exact k.zero

section
variable (f : FitW r) (m : late.Mem r) (h : Same r s)
include f h

theorem FitW.falls : Fall.Falls s :=
  ⟨by rw [h 0x9F (by decide), h 0x433 (by decide), h 0x70A (by decide)]; exact f.airy.speed, by rw [h 0x1D (by decide)]; exact f.state⟩
theorem FitW.air : Falling.Airy s := f.airy.keeps (fun i hi => h i (by revert i; decide)) (.inl (h _ (by decide)))
theorem FitW.ground (one : s 0xB5 = 1) : Grounded s := by
  have g := f.grounded ((h _ (by decide)).symm.trans one)
  have e := h.airOf
  exact ⟨by rw [h 0x1D (by decide), e]; exact g.air, by rw [h 0x1D (by decide), e]; exact g.floor⟩

include m
theorem FitW.steady (z : r 0x70B = 0) : Steady s :=
  ⟨(f.falls h).state, Fall.walks (h.dry (mem_dry m).1) (f.falls h) ((h _ (by decide)).trans z)⟩

/-- **What is asked of him up and down**, on the screen. -/
theorem FitW.strolls (e8 : r 0x0E = 8) (one : s 0xB5 = 1) : Strolls s where
  dry := h.dry (mem_dry m).1
  engine := (h _ (by decide)).trans e8
  one := one
  land := by rw [h _ (by decide), (mem_dry m).2]; decide
  falls := f.falls h
  row z := ((f.air h).row z).1
  speed := by rw [h _ (by decide)]; exact f.speed

theorem FitW.sane (e8 : r 0x0E = 8) (mv : Moved s q) (k : Sane (readX s)) : Sane (readX q) :=
  sane_wide ((h _ (by decide)).trans e8) (by rw [h _ (by decide), (mem_dry m).2]; decide) (h.dry (mem_dry m).1).spring (by rw [h _ (by decide)]; exact f.speed) mv.agree k

/-- A frame does not take him below the screen. -/
theorem FitW.low_page (e8 : r 0x0E = 8) (mv : Moved s q) : q 0xB5 ≤ 1 := by
  have p : s 0xB5 ≤ 1 := by rw [h _ (by decide)]; exact f.page
  have b := page_tall (c := s 0xCE) (m := s 0x416) p
  have n := tall_move (h.dry (mem_dry m).1) ((h _ (by decide)).trans e8) (f.falls h).state (vok_byte (f.falls h).speed) (UInt32.le_trans (by decide) b.1) (UInt32.le_trans b.2 (by decide))
  rw [← show tall q = tall (moveRam s) from tall_congr fun i hi => mv.agree i (by revert i; decide)] at n
  refine page_wide p (fun z => ?_) (fun one => ?_) n
  · rw [h 0xCE (by decide)]; exact f.top ((h _ (by decide)).symm.trans z)
  · have g := f.ground h one
    by_cases z : s 0x1D = 0
    · exact g.floor z
    · exact UInt16.lt_trans (g.air z) (by decide)

theorem FitW.sink (e8 : r 0x0E = 8) (mv : Moved s q) : Sink s q where
  dry := h.dry (mem_dry m).1
  engine := (h _ (by decide)).trans e8
  state := (f.falls h).state
  speed := vok_byte (f.falls h).speed
  move := mv.agree
  page := by rw [h _ (by decide)]; exact f.page
  page' := f.low_page m h e8 mv

/-- He comes down from above the screen. -/
theorem FitW.first (e8 : r 0x0E = 8) (mv : Moved s q) (z : s 0xB5 ≠ 1) (one : q 0xB5 = 1) : q 0xCE ≤ 5 := by
  have k := f.sink m h e8 mv
  exact top_low ((byte_two k.page).resolve_right z) one k.step
end

section
variable (f : FitW r) (m : late.Mem r) (z : r 0x70B = 0) (st : Steered r s) (mv : Moved s q)
include f m z st mv

/-- **His routine**, anywhere on the screen. -/
theorem FitW.ran : Wide.Ran s q := by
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
theorem FitW.moved : placeR r ≤ placeR q + 640 ∧ placeR q ≤ placeR r + 640 := by
  have R := f.ran m z st mv
  have a := R.left; have b := R.right
  rw [st.same.dist.2.2] at a b
  exact ⟨a, b⟩
/-- He is not left of the screen behind it. -/
theorem FitW.right_of : 256 * ((hc r).L.toNat : Int) ≤ placeR q := by
  have R := f.ran m z st mv
  have a := R.edge.1; have b := R.shown.1
  rw [st.same.dist.2.1] at a
  have := Wide.place_px q
  omega

/-- **With the push of a wall.** -/
theorem FitW.gain (p : Pushes q e) : placeR e ≤ placeR r + 640 ∨ Rimmed r e := by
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

/-! ## From the start of the frame to the collision -/

variable {c d : Plan.Core} {n : Nat}

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem kept_out : ∀ i ∈ allKept.held, i < 0x800 ∧ inRanges moveRanges i = false := by
  have : (allKept.held.all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, (a < 0x800 ∧ inRanges moveRanges a = false) ∧ inRanges hitRanges a = false := by decide

/-- **From the start of a frame to the collision**, or a paused frame: `stride_with` anywhere on the screen. -/
theorem stride_wide {w : List UInt16} (F : Follows w) (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : FitW c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) :
    Thru late.spec [] c fun c' => (Halted c.p.ram c' ∧ c'.p.ram 0x09 = c.p.ram 0x09) ∨ ∃ s, Strides c.p.ram s c' ∧ ∀ a ∈ w, c'.p.ram a = c.p.ram a := by
  refine (to_routine_with F h hf h2 m (steer_has e8 z z7)).bind fun c1 k => ?_
  rcases k with ⟨k, k9, _⟩ | ⟨k, _, k9, kl⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) (.inl ⟨k, k9⟩)
  have sm : Same c.p.ram c1.p.ram := k.same
  have eng : c1.p.ram 0x0E = 8 := (sm _ (by decide)).trans e8
  have st := steer_has eng ((sm _ (by decide)).trans z) ((sm _ (by decide)).trans z7)
  refine (Thru.drop (boxes c1 k.here k.stack eng (f.steady m sm z))).mono fun c2 ⟨⟨h', k2, m2⟩, bx⟩ => .inr ⟨c1.p.ram, ?_, fun a ha => ?_⟩
  · exact {
      here := h', stack := k2, steered := ⟨sm, k.ticks⟩, moved := m2, box := bx
      steer := st.same fun d hd => by
        simp only [stSteer, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> exact m2.same _ (by decide) (by decide)
      base := fun i hi => (m2.same i (saved_out i hi).1.1 (saved_out i hi).1.2).trans (k.saved i hi)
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

#print axioms FitW.of_whole
#print axioms FitW.gain
#print axioms FitW.sane
#print axioms FitW.sink
#print axioms stride_wide
end Smb.Level.Surface.Steer
