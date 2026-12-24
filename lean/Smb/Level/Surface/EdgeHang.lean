import Smb.Level.Surface.EdgeRover
import Smb.Level.Surface.HangTick

/-!
# The tick of any grab, also at the screen's edges

`edge_hang_tick`: `hang_tick` with `FitE` for `Fit8`, from pixel 3009.5 to 3162: who holds the pole behind the tick is `Hung`.
-/

/-! ## The numbers of 1-1

Places are in 1/256 pixel. -/

/-- Pixel 3009.5: the goombas are left of him. -/
local notation "begin_" => 770432
/-- Pixel 3136: the first column of the map by the pole. -/
local notation "columns" => 802816
/-- Pixel 3162: the middle of the pole. -/
local notation "mast" => 809472

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon
open Smb.Level.Room (lower)
open Smb.Bound.Sweep (Aligned)
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (X readX)
open Smb.Level.Surface.Home (World flagSlot gripCellsAt loaderCells Counting clearSky skyAt Flagged)
open Smb.Level.Surface.Map (Known)

variable {r s q e : Ram} {n : Nat} {c : Plan.Core}

/-- His routine keeps the screen's right edge 255 pixels from its left edge. -/
theorem edge_kept (spring : s 0x70E = 0) (sp : speedOk (s 0x57) = true) (ed : Stride.edge (hc s) = true) (wo : (hc s).L < 0xFF00) : Stride.edge (hc (moveRam s)) = true := by
  obtain ⟨lock, lr, hm⟩ := Stride.hc_move spring
  have st := Stride.stride_c (hc s) (Stride.speed s) lock lr 0 (Stride.speed_ok sp) ed wo
  simp only at st
  rw [← hm] at st
  exact st.2.1

/-! ## At the enemies -/

private theorem grip_all : ∀ a ∈ gripCellsAt, a ∈ all := by
  have : (gripCellsAt.all fun a => all.contains a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem still_out : ∀ a ∈ stage ++ [0x14, 0x1B, 0x30, 0x31, 0x32, 0x70B, 0x746, 0x747, 0x74E, 0x754], a < 0x800 ∧ inRanges moveRanges a = false ∧ inRanges hitRanges a = false := by
  have : ((stage ++ [0x14, 0x1B, 0x30, 0x31, 0x32, 0x70B, 0x746, 0x747, 0x74E, 0x754]).all fun a => decide (a < 0x800) && (!inRanges moveRanges a && !inRanges hitRanges a)) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem idle_stage : ∀ d ∈ Home.idle, d.1 ∈ stage := by
  have : (Home.idle.all fun d => stage.contains d.1) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem loader_stage {a : UInt16} (h : a ∈ loaderCells) : a ∈ stage := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
private theorem way_stage {d : UInt16 × VS} (h : d ∈ Home.way) : d.1 ∈ stage := List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨d, h, rfl⟩))
private theorem sky_stage {d : UInt16 × VS} (h : d ∈ clearSky) : d.1 ∈ stage := List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨d, h, rfl⟩))

private theorem flag_stage : (0xD4 : UInt16) ∈ stage := List.mem_append_right _ List.mem_cons_self

/-- Beside the pole's column there is nothing over the block. -/
private theorem shaft_tells : ((List.range 0x800).all fun k => !(shaft k.toUInt16 && k.toUInt16 &&& 0xF != 6) || Map.tells (Home.way ++ clearSky) (k.toUInt16, .set [0])) = true := by native_decide
private theorem straight_of (w : Known Home.way q) (k : Known clearSky q) : Straight q := by
  intro a ha n
  have l : a < 0x800 := by revert ha; unfold shaft; bv_decide
  have t := List.all_eq_true.1 shaft_tells a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 l))
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, ha, show (a &&& 0xF != 6) = true from bne_iff_ne.2 n] at t
  have t : Map.tells (Home.way ++ clearSky) (a, .set [0]) = true := by simpa using t
  simpa [VS.mem] using Map.tells_mem t (fun d hd => (List.mem_append.1 hd).elim (w d) (k d) : Known (Home.way ++ clearSky) q)

private theorem lower_run {v : UInt8} (h : v ≤ 0x18) : lower v ≤ 0x18 := by unfold lower; simp only [bne_iff_ne]; split <;> bv_decide

/-- `Counting` where he hangs. -/
private theorem stage_count (F : Stage r) (k : ∀ a ∈ loaderCells, e a = r a) {u : Nat} (hu : u ≤ 3) (n : (e 0x73D).toNat = (r 0x73D).toNat + u) (x : (e 0x86).toNat ≤ 0x6B) : Counting e := by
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
attribute [local irreducible] late last all scene stage Home.way loaderCells clearSky skyAt
variable (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8)
include x f m z r8

/-- **He has taken the pole**: at the enemies. -/
theorem Strides.edge_hung (V : Rove r) (hi : placeR r < mast) (F : Stage r) (z6 : r 0x746 = 0) (coins : Known slotCells r) (D : ∀ a ∈ staged, s a = r a) (p : AtPost c.p.ram) (on : Holds c.p.ram) {t t' : Plain}
    (et : t.ram = c.p.ram) (hd : Held t t') (out : ∀ a, a < 0x800 → inRanges hitRanges a = false → t'.ram a = c.p.ram a) (ke : ∀ a, a ∈ all ∨ a ∈ staged → e a = t'.ram a) :
    Cling r e ∧ Around e := by
  have h := x.steered.same
  obtain ⟨si, so⟩ := f.site m z x.steered x.moved r8 p
  have g {a : UInt16} (ha : a ∈ gripCellsAt) : e a = t'.ram a := ke a (.inl (grip_all a ha))
  have ce : e 0xCE = sideInput c.p.ram 0xCE := (g (by decide)).trans (hd.height.trans (by rw [et]))
  -- cells of his movement
  have mv {a : UInt16} (ha : a ∈ gripCellsAt) (l : a < 0x800 ∧ inRanges hitRanges a = false ∧ Mcell a = true) : e a = moveRam s a := (g ha).trans ((out a l.1 l.2.1).trans (x.moved.agree a l.2.2))
  -- cells that stay
  have off {a : UInt16} (ha : a ∈ stage ++ [0x14, 0x1B, 0x30, 0x31, 0x32, 0x70B, 0x746, 0x747, 0x74E, 0x754]) (w : a ∈ all ∨ a ∈ staged) (z : s a = r a) : e a = r a := by
    obtain ⟨l, o1, o2⟩ := still_out a ha
    exact (ke a w).trans ((out a l o2).trans ((x.moved.same a l o1).trans z))
  have sc {a : UInt16} (ha : a ∈ stage) : e a = r a := off (List.mem_append_left _ ha) (.inr (List.mem_cons_of_mem _ ha)) (D a (List.mem_cons_of_mem _ ha))
  have few {a : UInt16} (ha : a ∈ ([0x14, 0x1B, 0x30, 0x31, 0x32, 0x70B, 0x746, 0x747, 0x74E, 0x754] : List UInt16)) : e a = r a := by
    have c : a ∈ cells := by
      have : (([0x14, 0x1B, 0x30, 0x31, 0x32, 0x70B, 0x746, 0x747, 0x74E, 0x754] : List UInt16).all fun a => cells.contains a) = true := by native_decide
      simpa using List.all_eq_true.1 this a ha
    exact off (List.mem_append_right _ (by revert a; decide)) (.inl (all_cell c)) (h a c)
  have sp : speedOk (s 0x57) = true := by rw [h _ (by decide)]; exact f.speed
  have s8 : s 0x0E = 8 := (h _ (by decide)).trans r8
  -- the screen
  have ed : Stride.edge (hc s) = true := by rw [h.edge]; exact f.edge
  obtain ⟨u, hu, u73, usc⟩ := move_both (h.dry (mem_dry m).1).spring sp ed
  have hu := UInt8.le_iff_toNat_le.1 hu
  simp only [UInt8.reduceToNat] at hu
  have eL : (hc e).L = (hc (moveRam s)).L := by simp only [hc, HC.L, mv (a := 0x71A) (by decide) (by decide), mv (a := 0x71C) (by decide) (by decide)]
  have eR : (hc e).R = (hc (moveRam s)).R := by simp only [hc, HC.R, mv (a := 0x71B) (by decide) (by decide), mv (a := 0x71D) (by decide) (by decide)]
  have eC : (hc c.p.ram).L = (hc (moveRam s)).L := by simp only [hc, HC.L, x.moved.agree 0x71A (by decide), x.moved.agree 0x71C (by decide)]
  have rim := edge_kept (h.dry (mem_dry m).1).spring sp ed (by rw [h.left]; exact f.world)
  have wo := UInt16.lt_iff_toNat_lt.1 f.world
  have two : (0xFF00 : UInt16).toNat = 0xFF00 := rfl
  have s73 : (e 0x73D).toNat = (r 0x73D).toNat + u.toNat := by
    have a : e 0x73D = moveRam s 0x73D := (ke _ (.inr List.mem_cons_self)).trans ((out _ (by decide) (by decide)).trans (x.moved.agree _ (by decide)))
    have d := F.due
    rw [a, u73, D _ List.mem_cons_self, UInt8.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have q14 : c.p.ram 0x754 = e 0x754 ∧ c.p.ram 0x714 = e 0x714 :=
    ⟨((g (by decide)).trans (out _ (by decide) (by decide))).symm, ((g (by decide)).trans (out _ (by decide) (by decide))).symm⟩
  -- where he hangs
  have world : Known Home.way c.p.ram := fun d hd => by
    have o := still_out _ (List.mem_append_left _ (way_stage hd))
    rw [x.moved.same _ o.1 o.2.1, D _ (List.mem_cons_of_mem _ (way_stage hd))]; exact F.way d hd
  have sky : Known clearSky c.p.ram := fun d hd => by
    have o := still_out _ (List.mem_append_left _ (sky_stage hd))
    rw [x.moved.same _ o.1 o.2.1, D _ (List.mem_cons_of_mem _ (sky_stage hd))]; exact F.sky d hd
  have near := near_of si so
  have pl := hd.place (by rw [et]; exact near.imp_right fun a => ⟨a, straight_of world sky⟩) (by rw [et]; exact on)
  have sn : Smb.Level.Surface.Round.Sane (readX (moveRam s)) := sane_wide s8 (by rw [h _ (by decide), (mem_dry m).2]; decide) (h.dry (mem_dry m).1).spring sp (fun _ _ => rfl) (V.alike h.alike).sane
  refine ⟨{
    climbs := (g (by decide)).trans hd.state
    rest := ⟨(g (by decide)).trans hd.stop.1, (g (by decide)).trans hd.stop.2⟩
    page := (g (by decide)).trans pl.1
    side := by rw [g (a := 0x33) (by decide), g (a := 0x86) (by decide)]; exact pl.2
    one := (g (by decide)).trans ((out _ (by decide) (by decide)).trans p.2)
    top := by rw [ce]; exact (on.probe near).1
    high := by rw [ce]; exact x.edge_hold f m z r8 V hi p on
    wait := (mv (by decide) (by decide)).trans (move_wait s)
    run := ?_
    dir := by rw [mv (a := 0x45) (by decide) (by decide)]; exact sn.md
    right := ?_
    left := ⟨u.toNat, hu, ?_⟩
    rim := by rw [eL, ← eC]; exact on.rim (near.imp_right fun a => ⟨a, straight_of world sky⟩) (f.ran m z x.steered x.moved).shown
    hold := (g (by decide)).trans (hd.free (by rw [et]; exact on) (by unfold bgcEnter; rw [et, si.live, si.engine]; decide) (by rw [et]; exact p.2))
    lock := ?_
    area := (few (by decide)).trans (mem_dry m).2
    size := ?_
    calm := ⟨(few (by decide)).trans ?_, (few (by decide)).trans z6, (few (by decide)).trans ?_⟩ },
    ⟨⟨fun d hd => ?_, fun d hd => ?_, ?_⟩, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, (sc flag_stage).trans F.top⟩⟩
  · rw [mv (a := 0x783) (by decide) (by decide)]
    rcases move_run s8 with k | k <;> rw [k]
    · decide
    · rw [x.steered.ticks 0x783 (by decide)]
      exact lower_run F.run
  · rw [eL, eR]
    simp only [Stride.edge, Bool.and_eq_true, beq_iff_eq] at rim
    exact rim.1
  · rw [screen_left, screen_left, h.left] at usc
    rw [eL, usc]; exact Nat.mod_eq_of_lt (by omega)
  · have a : t'.ram 0x723 = c.p.ram 0x723 + 1 := hd.lock.trans (by rw [et])
    rw [g (by decide), a, x.moved.same 0x723 (by decide) (by decide), h _ (by decide), F.lock]; rfl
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
  · rw [sc (idle_stage d hd)]; exact F.idle d hd
  · rw [sc (way_stage hd)]; exact F.way d hd
  · refine stage_count F (fun a ha => sc (loader_stage ha)) hu s73 ?_
    rw [g (by decide)]; rcases pl.2 with ⟨_, k⟩ | ⟨_, k⟩ <;> rw [k] <;> decide
  · rw [sc (sky_stage hd)]; exact F.sky d hd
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

/-- **By the pole**: `post_side` with the cells `due`. -/
theorem Strides.edge_post_hung (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (H : Herd n n r) (V : Rove r) (hi : placeR r < mast) (F : Stage r) (z6 : r 0x746 = 0) (coins : Known slotCells r)
    (D : ∀ a ∈ staged, s a = r a) (p : AtPost c.p.ram) : Thru late.spec [] c (AtH n r) := by
  obtain ⟨si, so⟩ := f.site m z x.steered x.moved r8 p
  refine (Thru.drop (the_hit x.here x.stack si so)).bind fun c3 ⟨h3, k3, hit, hm⟩ => (Thru.drop (way stage_back h3 k3)).mono fun c4 ⟨h4, b, a4', s4⟩ => ?_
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
    exact .inl (FitW.right f.toFitW m z x.steered x.moved x.box sc e8 b1 (by omega) (by omega))
  | pole on held =>
    obtain ⟨t, t', et, et', k⟩ := held
    refine .inr ⟨by rw [kc _ (by decide), ← et']; exact k.routine, ?_⟩
    exact x.edge_hung f m z r8 V hi F z6 coins D p on et k (fun a l o => by rw [et']; exact hm a l o)
      (fun a ha => by rw [et']; exact ha.elim (a4 a) fun ha => a4' a (List.mem_append_right _ ha))

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ [0x0E, 0x6D, 0x86, 0x400]).all
    fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- **Above the screen** (`sky_side`). -/
theorem Strides.edge_sky_hung (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (H : Herd n n r) (lo : begin_ ≤ placeR r) (hi : placeR r < 1047936) (zero : c.p.ram 0xB5 = 0) :
    Thru late.spec V c (AtH n r) := by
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
  refine ⟨h', fun (y : UInt16 × VS) hy => ?_, fun a ha => (e a (by simp [ha])).trans (x.base a ha), H.same fun a ha => (e a (by simp [ha])).trans (x.held a ha),
    .inl (FitW.right f.toFitW m z x.steered x.moved x.box (fun a ha => e a (by simp [ha])) ((e _ (by simp)).trans x.eight.1) b1 (by omega) (by omega))⟩
  rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (List.mem_map_of_mem hy)))))]
  exact b y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))

/-! ## The tick -/

private theorem kept_out : ∀ i ∈ allKept.held, i < 0x800 ∧ inRanges moveRanges i = false := by
  have : (allKept.held.all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_moved : ∀ a ∈ saved, a < 0x800 ∧ inRanges moveRanges a = false := by decide

/-- `stride_wide` for cells that his movement may write: they are as they were in front of it. -/
theorem stride_by_wide {w : List UInt16} (F : Heads w) (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : FitW c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) :
    Thru late.spec [] c fun c' => (Halted c.p.ram c' ∧ c'.p.ram 0x09 = c.p.ram 0x09) ∨ ∃ s, Strides c.p.ram s c' ∧ ∀ a ∈ w, s a = c.p.ram a := by
  refine (to_routine_by F h hf h2 m (steer_has e8 z z7)).bind fun c1 k => ?_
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
      base := fun i hi => (m2.same i (saved_moved i hi).1 (saved_moved i hi).2).trans (k.saved i hi)
      held := fun i hi => (m2.same i (kept_out i hi).1 (kept_out i hi).2).trans (sm i (foe_cell (foe_kept i hi)))
      falls := by
        have g : Fall.Falls (moveRam c1.p.ram) := by
          rw [Stride.moveRam_eq]
          exact move_falls' (sm.dry (mem_dry m).1) (f.falls sm) (by rw [eng]; decide)
        exact g.congr fun i hi => m2.agree i (by revert i; decide)
      turn := (m2.same _ (by decide) (by decide)).trans k9
      free := (m2.same _ (by decide) (by decide)).trans ((sm _ (by decide)).trans z7) }
  · exact kl a ha

/-- **The tick of any grab**, at any size, anywhere on the screen: who holds the pole behind it is `Hung`. The premises are those of `stand_tick`, with `Stage` for `Front`. -/
theorem edge_hang_tick {c c' : Plan.Core} {k : Nat} (hn : n ≤ 401) (E : Entry late.Between c) (play : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0) (w : Rested c.p.ram)
    (f : FitE c.p.ram) (V : Rove c.p.ram) (H : Herd n n c.p.ram) (lo : begin_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < mast) (F : Stage c.p.ram) (un : Untouched c.p.ram)
    (t : Tick oneOne c k c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) : Hung c.p.ram c'.p.ram := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := play
  have z6 := un.task
  have coins : Known slotCells c.p.ram := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact slotBound_mem.2 ((clock_mem (passing_mem.1 (Area.ending_entry last_fits (Entry.widen late_last E) un.timer.toTimed).ram.mem)).slots a ha)
  refine ((late_tick (R := HungEnd) E fun d h' hf e => ?_).2 k c' t).2.ram.2 on
  have two := E.ram.two
  rw [← e] at m f H e8 z7 z lo hi w two V F z6 coins
  refine (stride_by_wide stage_heads h' hf two m f.toFitW e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, D⟩
  · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .of_ne (by rw [k.1.same _ (all_cell (by decide)), e8]; decide)⟩
  have wh := f.moved m z x.steered x.moved
  by_cases p : AtPost c1.p.ram
  · exact (x.edge_post_hung f m z e8 H V hi F z6 coins D p).bind fun c2 M => Thru.drop (M.ends hn)
  by_cases zero : c1.p.ram 0xB5 = 0
  · exact Thru.drop ((x.edge_sky_hung f m z H lo (by omega) zero).bind fun c2 M => M.ends hn)
  have one := (byte_two (f.low_page m x.steered.same e8 x.moved)).resolve_left zero
  have l : placeR c1.p.ram < columns := by
    rcases (by omega : placeR c1.p.ram < columns ∨ columns ≤ placeR c1.p.ram) with l | l
    · exact l
    · exact absurd ⟨⟨l, by omega⟩, one⟩ p
  have sh : Short c1.p.ram := ⟨by omega, l⟩
  exact Thru.drop ((Thru.both (x.short_side hn w H sh) (short_end x.here x.stack x.steer x.falls.state sh) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
    fun _ ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, .of_ne o.ne⟩)

#print axioms edge_hang_tick
end Smb.Level.Surface.Steer
