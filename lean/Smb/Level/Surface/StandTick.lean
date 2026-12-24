import Smb.Level.Surface.StandEnd
import Smb.Level.Surface.StandRun
import Smb.Level.Surface.SideTick
import Smb.Level.Surface.Holds

/-!
# The tick of a low grab, at any size, up to `Home.Stands`

`stand_tick`: who takes the pole in this tick and is at `$A2` or lower behind it, is `Landed`: `$0E` is 5 already, and everything `Home.Stands` asks of his cells, the map and the loader is there.
`Front` is what is asked of the RAM in front of the tick beside the premises of `side_tick`. `Landed.stands` adds the clocks; the screen's edge and `$45` it takes behind the tick (`edge`, `dir`).
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Sim.SideClimb.Grab
open Smb.Level.Room (lower)
open Smb.Bound.Sweep (Aligned)
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (X readX stopped stepX raw source)
open Smb.Level.Stride (speed)
open Smb.Level.Surface.Home (World flagSlot gripCellsAt loaderCells Counting)
open Smb.Level.Surface.Map (Known)

variable {r s q e : Ram} {n : Nat} {c : Plan.Core}

/-! ## His speed cells and the timers behind his movement -/

/-- `$700` and `$703` as they are in play. -/
def Quickened (r : Ram) : Prop := r 0x700 ≤ 0x40 ∧ (r 0x703 = 0 ∨ (0x1C ≤ r 0x703 ∧ r 0x703 ≤ 0x40))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem step_quick (x : X) (st lr area ab timer en sb coll : UInt8) (h : x.xa ≤ 0x40) (k : x.rs = 0 ∨ (0x1C ≤ x.rs ∧ x.rs ≤ 0x40)) (ok : speedOk (stepX x st lr area ab timer en sb coll).v = true) :
    (stepX x st lr area ab timer en sb coll).xa ≤ 0x40 ∧ ((stepX x st lr area ab timer en sb coll).rs = 0 ∨ (0x1C ≤ (stepX x st lr area ab timer en sb coll).rs ∧ (stepX x st lr area ab timer en sb coll).rs ≤ 0x40)) := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [speedOk] at ok
  constructor <;> simp only [stepX, xPhysics, animSpeed, imposeFriction, tbl3] at * <;> bv_decide

/-- **His movement keeps it.** -/
theorem Quickened.moved (h : Quickened s) (ok : speedOk (s 0x57) = true) : Quickened (moveRam s) := by
  have sp : speedOk (readX (raw (source s))).v = true := Stride.speed_ok ok
  have m := Stride.x_move s
  rw [Smb.Bound.Opening33.read_raw, Stride.source_x] at m sp
  have k := step_quick _ _ _ _ _ _ _ _ _ h.1 h.2 sp
  have a : moveRam s 0x700 = _ := congrArg X.xa m
  have b : moveRam s 0x703 = _ := congrArg X.rs m
  unfold Quickened; rw [a, b]; exact k

private theorem step_put (p : Ram) {i : UInt16} (h1 : airW.contains i = false) (h2 : ogW.contains i = false) : stepRam p i = Ram.set p 0x789 0x18 i := by
  unfold stepRam
  generalize Ram.set p 0x789 0x18 = q
  cases p 0x1D == 0 <;> cases p 0x1D == 1 <;> simp only [Bool.cond_true, Bool.cond_false]
  · exact falling_keep _ _ h1
  · exact jumpSwim_keep _ _ h1
  · exact onGroundApply_keep _ _ h2
  · exact onGroundApply_keep _ _ h2
private theorem move_put (r : Ram) {i : UInt16} (h : i = 0x783 ∨ i = 0x789) : moveRam r i = Ram.set (xPhysApply (source r)) 0x789 0x18 i := by
  rw [← step_put (xPhysApply (source r)) (i := i) (by rcases h with rfl | rfl <;> decide) (by rcases h with rfl | rfl <;> decide)]
  show moveRam r i = stepRam (msPreApply (ctrlInApply r)) i
  unfold moveRam scrollApply
  rcases h with rfl | rfl <;>
    · simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
      rfl

/-- `$789` is wound up. -/
theorem move_wait (r : Ram) : moveRam r 0x789 = 0x18 := (move_put r (.inr rfl)).trans (Ram.set_same _ _ _)
/-- `$783` is wound up to `$0A`, or stays. -/
theorem move_run (e8 : r 0x0E = 8) : moveRam r 0x783 = 0x0A ∨ moveRam r 0x783 = r 0x783 := by
  rw [move_put r (.inl rfl), Ram.set_ne _ _ (by decide)]
  have e : xPhysApply (source r) 0x783 = (xPhysics (xPhysInOf (source r))).runTimer := by unfold xPhysApply; exact Ram.set_same _ _ _
  rw [e]
  have t : (xPhysInOf (source r)).runTimer = r 0x783 := (source_cells r e8).2.2.2.1
  rw [← t]
  generalize xPhysInOf (source r) = i
  unfold xPhysics
  dsimp only
  split
  · exact .inl rfl
  · exact .inr rfl

/-! ## What is asked in front of the tick, and what is known behind it -/

/-- **In front of the tick.** -/
structure Front (r : Ram) : Prop where
  /-- No block bounces. -/
  idle : Known Home.idle r
  /-- The way to the castle, and the foot of the pole. -/
  way : Known Home.way r
  /-- The loader is short of the pole's columns, with 3 pixels to spare. -/
  load : Home.Loads 644 0 r
  due : (r 0x73D).toNat ≤ 60
  /-- The flag is in the sixth slot. -/
  flag : Known flagSlot r
  run : r 0x783 ≤ 0x18
  quick : Quickened r
  lock : r 0x723 ≤ 0x7D

/-- His cells, on the pole at `$A2` to `$A4` in the frame from `r`. -/
structure Own (r e : Ram) : Prop where
  climbs : e 0x1D = 3
  low : 0xA2 ≤ e 0xCE
  high : e 0xCE ≤ 0xA4
  wait : e 0x789 = 0x18
  run : e 0x783 ≤ 0x18
  quick : Quickened e
  right : (hc e).R = (hc e).L + 255
  left : ∃ u, u ≤ 3 ∧ (hc e).L.toNat = (hc r).L.toNat + u
  page : e 0x6D = 0x0C
  hold : e 0x490 = 0xFF
  lock : e 0x723 = r 0x723 + 1
  area : e 0x74E = 1
  size : (e 0x754, e 0x714) ∈ Home.sizes
  calm : e 0x70B = 0 ∧ e 0x746 = 0 ∧ e 0x747 = 0

theorem Own.same {e' : Ram} (h : Own r e) (k : ∀ i ∈ gripCellsAt, i ≠ 0x0E → e' i = e i) : Own r e' := by
  have eL : (hc e').L = (hc e).L := by simp only [hc, HC.L, k 0x71A (by decide) (by decide), k 0x71C (by decide) (by decide)]
  have eR : (hc e').R = (hc e).R := by simp only [hc, HC.R, k 0x71B (by decide) (by decide), k 0x71D (by decide) (by decide)]
  refine ⟨(k _ (by decide) (by decide)).trans h.climbs, ?_, ?_, (k _ (by decide) (by decide)).trans h.wait, ?_, ?_, by rw [eL, eR]; exact h.right, by rw [eL]; exact h.left,
    (k _ (by decide) (by decide)).trans h.page, (k _ (by decide) (by decide)).trans h.hold, (k _ (by decide) (by decide)).trans h.lock, (k _ (by decide) (by decide)).trans h.area, ?_,
    (k _ (by decide) (by decide)).trans h.calm.1, (k _ (by decide) (by decide)).trans h.calm.2.1, (k _ (by decide) (by decide)).trans h.calm.2.2⟩
  · rw [k 0xCE (by decide) (by decide)]; exact h.low
  · rw [k 0xCE (by decide) (by decide)]; exact h.high
  · rw [k 0x783 (by decide) (by decide)]; exact h.run
  · unfold Quickened; rw [k 0x700 (by decide) (by decide), k 0x703 (by decide) (by decide)]; exact h.quick
  · rw [k 0x754 (by decide) (by decide), k 0x714 (by decide) (by decide)]; exact h.size

/-- **Behind the tick.** -/
structure Landed (r r' : Ram) : Prop where
  own : Own r r'
  world : World r'
  engine : r' 0x0E = 5

/-! ## At the enemies -/

private theorem grip_all : ∀ a ∈ gripCellsAt, a ∈ all := by
  have : (gripCellsAt.all fun a => all.contains a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
/-- What neither his movement nor the collision writes. -/
private theorem still_out : ∀ a ∈ scene ++ [0x14, 0x1B, 0x30, 0x31, 0x32, 0x70B, 0x723, 0x746, 0x747, 0x74E, 0x754], a < 0x800 ∧ inRanges moveRanges a = false ∧ (a = 0x723 ∨ inRanges hitRanges a = false) := by
  have : ((scene ++ [0x14, 0x1B, 0x30, 0x31, 0x32, 0x70B, 0x723, 0x746, 0x747, 0x74E, 0x754]).all fun a => decide (a < 0x800) && (!inRanges moveRanges a && (a == 0x723 || !inRanges hitRanges a))) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem scene_not : ∀ a ∈ scene, a ≠ 0x723 := by
  have : (scene.all fun a => a != 0x723) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem idle_scene : ∀ d ∈ Home.idle, d.1 ∈ scene := by
  have : (Home.idle.all fun d => scene.contains d.1) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem loader_scene {a : UInt16} (h : a ∈ loaderCells) : a ∈ scene := List.mem_append_left _ (List.mem_append_right _ h)
private theorem way_scene {d : UInt16 × VS} (h : d ∈ Home.way) : d.1 ∈ scene := List.mem_append_right _ (List.mem_map.2 ⟨d, h, rfl⟩)

private theorem grab_490 (col : UInt8) (q : Ram) {i : UInt16} (h : i = 0x490) : grabbedOf col q i = q i := by
  have n : (i == 0x1D) = false ∧ (i == 0x57) = false ∧ (i == 0x705) = false ∧ (i == 0x33) = false ∧ (i == 0x86) = false ∧ (i == 0x6D) = false ∧
      (i == 14) = false ∧ (i == 0x10F) = false ∧ (i == 0x70F) = false ∧ (i == 0x713) = false ∧ (i == 0xFC) = false ∧ (i == 0x723) = false ∧
      (i == 15) = false ∧ (i == 16) = false ∧ (i == 17) = false ∧ (i == 18) = false ∧ (i == 19) = false := by rw [h]; decide
  obtain ⟨a, b, c, d, e, f, g, h, j, k, l, m, n, o, p, q, r⟩ := n
  simp only [grabbedOf, snap, award, swept, Smb.Sim.SideClimb.Grab.cleared, arm, a, b, c, d, e, f, g, h, j, k, l, m, n, o, p, q, r, Bool.false_and, Bool.or_self, Bool.cond_false]
private theorem foot_490 (q : Ram) (y : UInt8) (imp : Smb.Routine.impeded cart q y = false) {i : UInt16} (h : i = 0x490) : footApply q y i = q i := by
  have n : (i == 0x1D) = false ∧ (i == 0xCE) = false ∧ (i == 0x9F) = false ∧ (i == 0x433) = false ∧ (i == 0x484) = false := by rw [h]; decide
  obtain ⟨n1, n2, n3, n4, n5⟩ := n
  unfold footApply; simp only [n1, n2, n3, n4, n5, imp, Bool.or_self, Bool.and_false, Bool.cond_false]
private theorem pre_490 (r : Ram) (en : bgcEnter r = true) (one : r 0xB5 = 1) {i : UInt16} (h : i = 0x490) : bgcPre r i = 0xFF := by
  have n : (i == 0x1D) = false ∧ (i == 0x490) = true := by rw [h]; decide
  unfold bgcPre; simp only [en, one, n.1, n.2, BEq.rfl, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true]

/-- Where he takes hold, `$490` is `$FF`. -/
theorem _root_.Smb.Level.Surface.Held.free {t t' : Plain} (h : Held t t') (on : Holds t.ram) (en : bgcEnter t.ram = true) (one : t.ram 0xB5 = 1) : t'.ram 0x490 = 0xFF := by
  have k : ∀ i : UInt16, i = 0x490 → t'.ram i = 0xFF := fun i e => by
    have o : bgcOut i = false ∧ (i == 0xEB) = false := by rw [e]; decide
    exact (h.cells i o.1).trans ((grab_490 _ _ e).trans ((side_eq _ _ i o.2).trans ((foot_490 _ _ (on_imp on.1) e).trans (pre_490 _ en one e))))
  exact k _ rfl

private theorem lock_in : ∀ v : UInt8, v ≤ 0x7D → v + 1 ∈ Home.locks := by
  have : ∀ k < 0x7E, (k.toUInt8 + 1) ∈ Home.locks := by native_decide
  intro v h
  have := this v.toNat (Nat.lt_succ_of_le (UInt8.le_iff_toNat_le.1 h))
  rwa [show v.toNat.toUInt8 = v from UInt8.ofNat_toNat] at this

private theorem lower_run {v : UInt8} (h : v ≤ 0x18) : lower v ≤ 0x18 := by unfold lower; simp only [bne_iff_ne]; split <;> bv_decide

/-- `Counting` where he hangs. -/
theorem Front.count (F : Front r) (k : ∀ a ∈ loaderCells, e a = r a) {u : Nat} (hu : u ≤ 3) (n : (e 0x73D).toNat = (r 0x73D).toNat + u) (x : (e 0x86).toNat ≤ 0x6B) : Counting e := by
  refine ⟨by omega, ?_⟩
  rw [show (e 0x86).toNat - 0x6B = 0 by omega]
  obtain ⟨i, g⟩ := F.load
  have d := F.due
  have g1 := g.room
  refine ⟨i, g.from81, g.upTo, fun d hd => ?_, by omega, by omega⟩
  have c : d.1 ∈ loaderCells := by
    have := List.all_eq_true.1 (List.all_eq_true.1 Home.own_loader i (List.mem_range.2 (Nat.lt_succ_of_le g.upTo))) d hd
    simpa using this
  rw [k _ c]; exact g.own d hd

section
attribute [local irreducible] late last all scene Home.way loaderCells
variable (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8)
include x f m r8

/-- **He has taken the pole at `$A2` or lower**: at the enemies. -/
theorem Strides.stuck (V : Rove r) (F : Front r) (z6 : r 0x746 = 0) (coins : Known slotCells r) (D : ∀ a ∈ due, s a = r a) (p : AtPost c.p.ram) (on : Holds c.p.ram) {t t' : Plain}
    (et : t.ram = c.p.ram) (hd : Held t t') (out : ∀ a, a < 0x800 → inRanges hitRanges a = false → t'.ram a = c.p.ram a) (ke : ∀ a, a ∈ all ∨ a ∈ due → e a = t'.ram a) (low : 0xA2 ≤ e 0xCE) :
    Own r e ∧ World e ∧ Known flagSlot e ∧ Known slotCells e := by
  have h := x.steered.same
  obtain ⟨si, so⟩ := f.site m r8 h x.moved p
  have g {a : UInt16} (ha : a ∈ gripCellsAt) : e a = t'.ram a := ke a (.inl (grip_all a ha))
  have ce : e 0xCE = sideInput c.p.ram 0xCE := (g (by decide)).trans (hd.height.trans (by rw [et]))
  have re : Ready c.p.ram := by
    rcases near_of si so with a | a
    · exact a
    · rw [ce] at low; exact (u8_absurd (by have := a.beside.y; bv_decide : sideInput c.p.ram 0xCE < 0xA2) low).elim
  have pl := hd.place (.inl (by rw [et]; exact re)) (by rw [et]; exact on)
  -- cells of his movement
  have mv {a : UInt16} (ha : a ∈ gripCellsAt) (l : a < 0x800 ∧ inRanges hitRanges a = false ∧ Mcell a = true) : e a = moveRam s a := (g ha).trans ((out a l.1 l.2.1).trans (x.moved.agree a l.2.2))
  -- cells that stay
  have off {a : UInt16} (ha : a ∈ scene ++ [0x14, 0x1B, 0x30, 0x31, 0x32, 0x70B, 0x723, 0x746, 0x747, 0x74E, 0x754]) (n : a ≠ 0x723) (w : a ∈ all ∨ a ∈ due) (z : s a = r a) : e a = r a := by
    obtain ⟨l, o1, o2⟩ := still_out a ha
    exact (ke a w).trans ((out a l (o2.resolve_left n)).trans ((x.moved.same a l o1).trans z))
  have sc {a : UInt16} (ha : a ∈ scene) : e a = r a := off (List.mem_append_left _ ha) (scene_not a ha) (.inr (List.mem_cons_of_mem _ ha)) (D a (List.mem_cons_of_mem _ ha))
  have few {a : UInt16} (ha : a ∈ ([0x14, 0x1B, 0x30, 0x31, 0x32, 0x70B, 0x746, 0x747, 0x74E, 0x754] : List UInt16)) : e a = r a := by
    have c : a ∈ cells := by
      have : (([0x14, 0x1B, 0x30, 0x31, 0x32, 0x70B, 0x746, 0x747, 0x74E, 0x754] : List UInt16).all fun a => cells.contains a) = true := by native_decide
      simpa using List.all_eq_true.1 this a ha
    exact off (List.mem_append_right _ (by revert a; decide)) (by revert a; decide) (.inl (all_cell c)) (h a c)
  have sp : speedOk (s 0x57) = true := by rw [h _ (by decide)]; exact f.speed
  have s8 : s 0x0E = 8 := (h _ (by decide)).trans r8
  -- the screen
  have ed : Stride.edge (hc s) = true := by rw [h.edge]; exact f.edge
  obtain ⟨u, hu, u73, usc⟩ := move_both (h.dry (mem_dry m).1).spring sp ed
  have hu := UInt8.le_iff_toNat_le.1 hu
  simp only [UInt8.reduceToNat] at hu
  have eL : (hc e).L = (hc (moveRam s)).L := by simp only [hc, HC.L, mv (a := 0x71A) (by decide) (by decide), mv (a := 0x71C) (by decide) (by decide)]
  have eR : (hc e).R = (hc (moveRam s)).R := by simp only [hc, HC.R, mv (a := 0x71B) (by decide) (by decide), mv (a := 0x71D) (by decide) (by decide)]
  have rim := (f.rim m h (fun a ha => rfl)).edge
  have wo := UInt16.lt_iff_toNat_lt.1 f.world
  have two : (0xFF00 : UInt16).toNat = 0xFF00 := rfl
  have s73 : (e 0x73D).toNat = (r 0x73D).toNat + u.toNat := by
    have a : e 0x73D = moveRam s 0x73D := (ke _ (.inr List.mem_cons_self)).trans ((out _ (by decide) (by decide)).trans (x.moved.agree _ (by decide)))
    have d := F.due
    rw [a, u73, D _ List.mem_cons_self, UInt8.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have q14 : c.p.ram 0x754 = e 0x754 ∧ c.p.ram 0x714 = e 0x714 :=
    ⟨((g (by decide)).trans (out _ (by decide) (by decide))).symm, ((g (by decide)).trans (out _ (by decide) (by decide))).symm⟩
  refine ⟨⟨(g (by decide)).trans hd.state, low, by rw [ce]; exact x.hold f m r8 V p on, (mv (by decide) (by decide)).trans (move_wait s), ?_, ?_, ?_, ⟨u.toNat, hu, ?_⟩, (g (by decide)).trans pl.1,
    (g (by decide)).trans (hd.free (by rw [et]; exact on) (by unfold bgcEnter; rw [et, si.live, si.engine]; decide) (by rw [et]; exact p.2)), ?_, (few (by decide)).trans (mem_dry m).2, ?_,
    (few (by decide)).trans ?_, (few (by decide)).trans z6, (few (by decide)).trans ?_⟩, ⟨fun d hd => ?_, fun d hd => ?_, ?_⟩, fun d hd => ?_, fun d hd => ?_⟩
  · rw [mv (a := 0x783) (by decide) (by decide)]
    rcases move_run s8 with k | k <;> rw [k]
    · decide
    · rw [x.steered.ticks 0x783 (by decide)]
      exact lower_run F.run
  · have k := Quickened.moved (s := s) (by unfold Quickened; rw [h 0x700 (by decide), h 0x703 (by decide)]; exact F.quick) sp
    unfold Quickened at k ⊢; rw [mv (a := 0x700) (by decide) (by decide), mv (a := 0x703) (by decide) (by decide)]; exact k
  · rw [eL, eR]
    simp only [Stride.edge, Bool.and_eq_true, beq_iff_eq] at rim
    exact rim.1
  · rw [screen_left, screen_left, h.left] at usc
    rw [eL, usc]; exact Nat.mod_eq_of_lt (by omega)
  · have a : t'.ram 0x723 = c.p.ram 0x723 + 1 := hd.lock.trans (by rw [et])
    rw [g (by decide), a, x.moved.same 0x723 (by decide) (by decide), h _ (by decide)]
  · rw [← q14.1, ← q14.2]
    have g : c.p.ram 0x714 = 0 ∨ c.p.ram 0x714 = 4 := by
      have ok : (gAt late.G 0x714).sub (.set [0, 4]) = true := by native_decide
      simpa [VS.mem] using VS.sub_sound ok (x.here.mem.glob 0x714)
    have two : c.p.ram 0x754 = 0 ∨ c.p.ram 0x754 = 1 := byte_two si.size
    rcases two with e | e
    · rcases g with g | g <;> (rw [e, g]; decide)
    · have : c.p.ram 0x714 = 0 := si.crouch.resolve_right fun h => by rw [h] at e; cases e
      rw [e, this]; decide
  · have := x.eight.2
    rwa [x.moved.same 0x70B (by decide) (by decide), h _ (by decide)] at this
  · have := x.free
    rwa [x.moved.same 0x747 (by decide) (by decide), h _ (by decide)] at this
  · rw [sc (idle_scene d hd)]; exact F.idle d hd
  · rw [sc (way_scene hd)]; exact F.way d hd
  · refine F.count (fun a ha => sc (loader_scene ha)) hu s73 ?_
    rw [g (by decide)]; rcases pl.2 with ⟨_, k⟩ | ⟨_, k⟩ <;> rw [k] <;> decide
  · have : d.1 ∈ ([0x14, 0x1B, 0x30, 0x31, 0x32, 0x70B, 0x746, 0x747, 0x74E, 0x754] : List UInt16) := by
      simp only [flagSlot, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> (dsimp only; decide)
    rw [few this]; exact F.flag d hd
  · have : d.1 ∈ ([0x14, 0x1B, 0x30, 0x31, 0x32, 0x70B, 0x746, 0x747, 0x74E, 0x754] : List UInt16) := by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
      exact (by decide : ∀ a ∈ slots, a ∈ ([0x14, 0x1B, 0x30, 0x31, 0x32, 0x70B, 0x746, 0x747, 0x74E, 0x754] : List UInt16)) a ha
    rw [few this]; exact coins d hd
end

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem foe_out : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges hitRanges a = false := by decide
private theorem body_plain : plain bodyC = true := by native_decide

/-- **At the enemies**: he goes on, or he holds the pole; and at `$A2` or lower everything is there. -/
structure AtG (n : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top c
  body : Has bodyC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  herd : Herd n n c.p.ram
  how : (∃ m, Right m c.p.ram) ∨ c.p.ram 0x0E = 4 ∧ (0xA2 ≤ c.p.ram 0xCE → Own r c.p.ram ∧ World c.p.ram ∧ Known flagSlot c.p.ram ∧ Known slotCells c.p.ram)

/-- **By the pole**: `post_side` with the cells `due`. -/
theorem Strides.post_stand (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (H : Herd n n r) (V : Rove r) (F : Front r) (z6 : r 0x746 = 0) (coins : Known slotCells r)
    (D : ∀ a ∈ due, s a = r a) (p : AtPost c.p.ram) : Thru late.spec [] c (AtG n r) := by
  obtain ⟨si, so⟩ := f.site m r8 x.steered.same x.moved p
  refine (Thru.drop (the_hit x.here x.stack si so)).bind fun c3 ⟨h3, k3, hit, hm⟩ => (Thru.drop (way scene_back h3 k3)).mono fun c4 ⟨h4, b, a4', s4⟩ => ?_
  have a4 : ∀ i ∈ all, c4.p.ram i = c3.p.ram i := fun i hi => a4' i (List.mem_append_left _ hi)
  have kc (i : UInt16) (hi : i ∈ cells) : c4.p.ram i = c3.p.ram i := a4 i (all_cell hi)
  refine ⟨h4, b.unsort body_plain, fun i hi => (s4 i hi).trans ((hm i (saved_out i hi).1 (saved_out i hi).2).trans (x.base i hi)), H.same fun i hi => ?_, ?_⟩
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
    obtain ⟨t, t', et, et', k⟩ := held
    refine .inr ⟨by rw [kc _ (by decide), ← et']; exact k.routine, fun low => ?_⟩
    exact x.stuck f m r8 V F z6 coins D p on et k (fun a l o => by rw [et']; exact hm a l o)
      (fun a ha => by rw [et']; exact ha.elim (a4 a) fun ha => a4' a (List.mem_append_right _ ha)) low

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ [0x0E, 0x6D, 0x86, 0x400]).all
    fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- **Above the screen** (`sky_side`). -/
theorem Strides.sky_stand (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (H : Herd n n r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936) (z : c.p.ram 0xB5 = 0) :
    Thru late.spec V c (AtG n r) := by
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

/-! ## The end of the frame -/

/-- **What is said of the end of the frame.** -/
def LowEnd (r r' : Ram) : Prop := r' 0x0E = 4 ∨ r' 0x0E = 5 → 0xA2 ≤ r' 0xCE → Landed r r'
theorem LowEnd.of_ne {r' : Ram} (h : r' 0x0E ≠ 4 ∧ r' 0x0E ≠ 5) : LowEnd r r' := fun k => (k.elim h.1 h.2).elim
theorem LowEnd.out {r' : Ram} (o : Hits.Out r') : LowEnd r r' := by
  unfold Hits.Out at o
  exact .of_ne ⟨fun e => by rw [e] at o; exact absurd o (by decide), fun e => by rw [e] at o; exact absurd o (by decide)⟩

private theorem foes_from {e : Ram} (b : Has bodyC e) (does : e 0x0E = 4) (o : Own r e) (w : World e) (g : Known flagSlot e) (k : Known slotCells e) : Has Home.lowFoes e := by
  refine Has.sort fun d hd => ?_
  simp only [List.mem_append] at hd
  rcases hd with ((((hd | hd) | hd) | hd) | hd) | hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, does]
    · simp [VS.mem, o.climbs]
    · have : ∀ v : UInt8, 0xA2 ≤ v → v ≤ 0xA4 → v = 0xA2 ∨ v = 0xA3 ∨ v = 0xA4 := by intro v; bv_decide
      rcases this _ o.low o.high with h | h | h <;> (dsimp only; rw [h]; decide)
    · simp [VS.mem, o.calm.1]
    · simp [VS.mem, o.calm.2.1]
    · simp [VS.mem, o.calm.2.2]
  · exact g d hd
  · exact k d hd
  · exact w.idle d hd
  · exact w.way d hd
  · exact b d hd

/-- **From the enemies to the end of the frame.** -/
theorem AtG.ends (hn : n ≤ 401) (x : AtG n r c) : Thru late.spec V c (late.Ran LowEnd r) := by
  rcases x.how with ⟨m, g⟩ | ⟨does, how⟩
  · refine (Hits.half_path hn hn x.here x.body x.herd g).mono fun c2 P => ⟨P.here, P.flags, P.mem, P.two, fun i hi => (P.same i hi).trans (x.saved i hi), ?_⟩
    rcases P.rel.2.2 with o | ⟨e, _⟩
    · exact .out o
    · exact .of_ne (by rw [e]; decide)
  have half := else_half (by omega) (.inr (.inl rfl)) x.here x.body x.herd does
  by_cases low : 0xA2 ≤ c.p.ram 0xCE
  · obtain ⟨o, w, g, k⟩ := how low
    refine (Thru.both half (Home.low_run x.here (foes_from x.body does o w g k) w) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)).mono fun c2 ⟨R, _, w', e5, own⟩ =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), fun _ _ => ⟨o.same own, w', e5⟩⟩
  · refine half.mono fun c2 R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), ?_⟩
    rcases R.rel.2 with h | h
    · exact .out h.1
    · exact fun _ l => absurd (h.2 ▸ l) low

/-- **The tick of a low grab**, at any size: who holds the pole behind it at `$A2` or lower is `Landed`. The premises are those of `side_tick` without the screen's edge, and `Rove`, `Front`, `Untouched`. -/
theorem stand_tick {c c' : Plan.Core} {k : Nat} (hn : n ≤ 401) (E : Entry late.Between c) (play : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0) (w : Rested c.p.ram)
    (f : Fit8 c.p.ram) (V : Rove c.p.ram) (H : Herd n n c.p.ram) (lo : 770432 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 815232) (F : Front c.p.ram) (un : Untouched c.p.ram)
    (t : Tick oneOne c k c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) (low : 0xA2 ≤ c'.p.ram 0xCE) : Landed c.p.ram c'.p.ram := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := play
  have z6 := un.task
  have coins : Known slotCells c.p.ram := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact slotBound_mem.2 ((clock_mem (passing_mem.1 (Area.ending_entry last_fits (Entry.widen late_last E) un.timer.toTimed).ram.mem)).slots a ha)
  refine ((late_tick (R := LowEnd) E fun d h' hf e => ?_).2 k c' t).2.ram.2 on low
  have two := E.ram.two
  rw [← e] at m f H e8 z7 z lo hi w two V F z6 coins
  refine (stride_by due_heads h' hf two m f.toFit7 e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, D⟩
  · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .of_ne (by rw [k.1.same _ (all_cell (by decide)), e8]; decide)⟩
  have wh := f.moved m x.steered.same x.moved
  by_cases p : AtPost c1.p.ram
  · exact (x.post_stand f m e8 H V F z6 coins D p).bind fun c2 M => Thru.drop (M.ends hn)
  by_cases zero : c1.p.ram 0xB5 = 0
  · exact Thru.drop ((x.sky_stand f m H lo (by omega) zero).bind fun c2 M => M.ends hn)
  have one := (byte_two (f.low m e8 x.steered.same x.moved)).resolve_left zero
  have l : placeR c1.p.ram < 802816 := by
    rcases (by omega : placeR c1.p.ram < 802816 ∨ 802816 ≤ placeR c1.p.ram) with l | l
    · exact l
    · exact absurd ⟨⟨l, by omega⟩, one⟩ p
  have sh : Short c1.p.ram := ⟨by omega, l⟩
  exact Thru.drop ((Thru.both (x.short_side hn w H sh) (short_end x.here x.stack x.steer x.falls.state sh) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
    fun _ ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, .of_ne o.ne⟩)

/-! ## `Home.Stands` -/

private theorem edge_in {l : Nat} (lo : 0xBD9 ≤ l) (hi : l ≤ 0xC49) : l ∈ Home.edges := by
  have : ∀ k < 0x71, 0xBD9 + k ∈ Home.edges := by native_decide
  have := this (l - 0xBD9) (by omega)
  rwa [show 0xBD9 + (l - 0xBD9) = l by omega] at this

private theorem halves {p x : UInt8} : (Smb.Bound.SpeedLink.pos16 p x).toNat / 256 = p.toNat ∧ (Smb.Bound.SpeedLink.pos16 p x).toNat % 256 = x.toNat := by
  have e : (Smb.Bound.SpeedLink.pos16 p x).toNat = 256 * p.toNat + x.toNat := by
    have : Smb.Bound.SpeedLink.pos16 p x = p.toUInt16 * 256 + x.toUInt16 := by simp only [Smb.Bound.SpeedLink.pos16]; bv_decide
    have := p.toNat_lt; have := x.toNat_lt
    simp only [*, UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, UInt16.toNat_ofNat]; omega
  have := x.toNat_lt
  omega

/-- The screen's edges as `Home.Swift` wants them. -/
theorem Own.edges {r' : Ram} (h : Own r r') (lo : 0xBD9 ≤ (hc r').L.toNat) (hi : (hc r').L.toNat ≤ 0xC49) : ∃ n ∈ Home.edges, Known (Home.edgeCells n) r' ∧ n ≤ 0xC49 := by
  refine ⟨_, edge_in lo hi, fun d hd => ?_, hi⟩
  have R : (hc r').R.toNat = (hc r').L.toNat + 255 := by
    rw [h.right, UInt16.toNat_add]
    have : (255 : UInt16).toNat = 255 := rfl
    omega
  have a := halves (p := r' 0x71A) (x := r' 0x71C)
  have b := halves (p := r' 0x71B) (x := r' 0x71D)
  have a : (hc r').L.toNat / 256 = (r' 0x71A).toNat ∧ (hc r').L.toNat % 256 = (r' 0x71C).toNat := a
  have b : (hc r').R.toNat / 256 = (r' 0x71B).toNat ∧ (hc r').R.toNat % 256 = (r' 0x71D).toNat := b
  rw [R] at b
  simp only [Home.edgeCells, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> refine Home.one_mem ?_ <;> dsimp only
  · rw [a.1]; exact UInt8.ofNat_toNat.symm
  · rw [a.2]; exact UInt8.ofNat_toNat.symm
  · rw [b.1]; exact UInt8.ofNat_toNat.symm
  · rw [b.2]; exact UInt8.ofNat_toNat.symm

private theorem tells_known {l m : Cells} {r : Ram} (t : (l.all fun d => Map.tells m d) = true) (h : Known m r) : Known l r :=
  fun d hd => Map.tells_mem (List.all_eq_true.1 t d hd) h

/-- **`Home.Stands` behind the tick**, with the clocks (`Wide.OpenAt.next`), the screen's edge and `$45`. -/
theorem Landed.stands {c' : Plan.Core} (h : Landed r c'.p.ram) (F : r 0x723 ≤ 0x7D) (entry : Entry last.Between c') (al : Aligned c') (up : c'.p.ram 0x759 = 0) (un : Untouched c'.p.ram)
    (lo : 0xBD9 ≤ (hc c'.p.ram).L.toNat) (hi : (hc c'.p.ram).L.toNat ≤ 0xC49) (dir : c'.p.ram 0x45 = 1 ∨ c'.p.ram 0x45 = 2) : Home.Stands c' where
  entry := entry
  aligned := al
  up := up
  untouched := un
  auto d hd := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact Home.one_mem h.engine
    · exact Home.one_mem h.own.calm.1
    · exact Home.one_mem h.own.calm.2.1
    · exact Home.one_mem h.own.calm.2.2
  world := h.world
  wait := h.own.wait
  run := h.own.run
  swift := ⟨h.own.quick.1, h.own.quick.2, dir, h.own.edges lo hi⟩
  low := UInt8.le_trans (by decide) h.own.low
  high := h.own.high
  page := h.own.page
  hold := .inr h.own.hold
  lock := by rw [h.own.lock]; exact lock_in _ F
  area := h.own.area
  size := h.own.size
  pole := tells_known Home.pole_way h.world.way

#print axioms stand_tick
#print axioms Landed.stands
end Smb.Level.Surface.Steer
