import Smb.Level.Surface.StandTick
import Smb.Level.Surface.HangEnd
import Smb.Level.Surface.HangHead
import Smb.Level.Surface.StrollHigh
import Smb.Level.Surface.StandRove
import Smb.Level.Surface.HangRim

/-!
# The tick of any grab, at any size: `Home.LowAny` and `Home.HighAny`

`hang_tick`: who holds the pole behind the tick has everything on it that the ways to the castle ask for (`Cling`), at `$08` to `$A4`; at `$A2` or lower `$0E` is 5 already, above it the slide begins.
`Hung.low_any`, `Hung.high_any`: the starts of `StrollLow` and `StrollHigh`, for whoever hangs on the left side (`side_tick`). `Landed.low_any` is the first of them from `stand_tick`.
In front of the tick `Stage` is asked for: `Front` without `$700` and `$703`, and the upper rows of the map.
-/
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

/-! ## From `Landed` -/

private theorem lock_in : ∀ v : UInt8, v ≤ 0x7D → v + 1 ∈ Home.locks := by
  have : ∀ k < 0x7E, (k.toUInt8 + 1) ∈ Home.locks := by native_decide
  intro v h
  have := this v.toNat (Nat.lt_succ_of_le (UInt8.le_iff_toNat_le.1 h))
  rwa [show v.toNat.toUInt8 = v from UInt8.ofNat_toNat] at this

/-- **`LowAny` from `stand_tick`.** `G` is `Grab.grab_any`, `left` is `side_tick`; the upper rows are asked for behind the tick. -/
theorem Landed.low_any {hi col : UInt8} {c' : Plan.Core} (h : Landed r c'.p.ram) (l : r 0x723 ≤ 0x7D) (G : Grab.Grabbed hi col r c'.p.ram) (left : c'.p.ram 0x33 = 1) (entry : Entry last.Between c') (al : Aligned c')
    (up : c'.p.ram 0x759 = 0) (un : Untouched c'.p.ram) (place : c'.p.ram 0x86 = 0x59) (sky : Known clearSky c'.p.ram) (dir : c'.p.ram 0x45 ∈ ([0, 1, 2, 3] : List UInt8)) : Home.LowAny c' where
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
  sky := sky
  climbs := h.own.climbs
  rest := ⟨G.speed, G.force⟩
  page := h.own.page
  place := place
  face := left
  one := G.screen
  height := ⟨UInt8.le_trans (by decide) h.own.low, h.own.high⟩
  wait := h.own.wait
  run := h.own.run
  hold := .inr h.own.hold
  lock := by rw [h.own.lock]; exact lock_in _ l
  area := h.own.area
  dir := dir

/-! ## In front of the tick, and behind it -/

/-- **In front of the tick.** The first six are facts of the map, the loader and the flag. -/
structure Stage (r : Ram) : Prop where
  /-- No block bounces. -/
  idle : Known Home.idle r
  way : Known Home.way r
  /-- Rows 0 to 7 of the columns 196 to 204. -/
  sky : Known clearSky r
  /-- The loader is short of the pole's columns, with 3 pixels to spare. -/
  load : Home.Loads 644 0 r
  due : (r 0x73D).toNat ≤ 60
  /-- The flag is in the sixth slot, -/
  flag : Known flagSlot r
  /-- and at the top. -/
  top : r 0xD4 = 0x30
  run : r 0x783 ≤ 0x18
  /-- No other grab has been counted. -/
  lock : r 0x723 = 0

/-- His cells on the pole, in the frame from `r`. -/
structure Cling (r e : Ram) : Prop where
  climbs : e 0x1D = 3
  rest : e 0x57 = 0 ∧ e 0x705 = 0
  page : e 0x6D = 0x0C
  side : (e 0x33 = 1 ∧ e 0x86 = 0x59) ∨ (e 0x33 = 2 ∧ e 0x86 = 0x67)
  one : e 0xB5 = 1
  top : 8 ≤ e 0xCE
  high : e 0xCE ≤ 0xA4
  wait : e 0x789 = 0x18
  run : e 0x783 ≤ 0x18
  dir : e 0x45 ≤ 3
  right : (hc e).R = (hc e).L + 255
  left : ∃ u, u ≤ 3 ∧ (hc e).L.toNat = (hc r).L.toNat + u
  /-- `Holds.rim`. -/
  rim : 0xB67 ≤ (hc e).L
  hold : e 0x490 = 0xFF
  lock : e 0x723 = 1
  area : e 0x74E = 1
  size : (e 0x754, e 0x714) ∈ Home.sizes
  calm : e 0x70B = 0 ∧ e 0x746 = 0 ∧ e 0x747 = 0

theorem Cling.same {e' : Ram} (h : Cling r e) (k : ∀ i ∈ gripCellsAt, i ≠ 0x0E → e' i = e i) : Cling r e' := by
  have eL : (hc e').L = (hc e).L := by simp only [hc, HC.L, k 0x71A (by decide) (by decide), k 0x71C (by decide) (by decide)]
  have eR : (hc e').R = (hc e).R := by simp only [hc, HC.R, k 0x71B (by decide) (by decide), k 0x71D (by decide) (by decide)]
  exact {
    climbs := by rw [k _ (by decide) (by decide)]; exact h.climbs
    rest := by rw [k 0x57 (by decide) (by decide), k 0x705 (by decide) (by decide)]; exact h.rest
    page := by rw [k _ (by decide) (by decide)]; exact h.page
    side := by rw [k 0x33 (by decide) (by decide), k 0x86 (by decide) (by decide)]; exact h.side
    one := by rw [k _ (by decide) (by decide)]; exact h.one
    top := by rw [k _ (by decide) (by decide)]; exact h.top
    high := by rw [k _ (by decide) (by decide)]; exact h.high
    wait := by rw [k _ (by decide) (by decide)]; exact h.wait
    run := by rw [k _ (by decide) (by decide)]; exact h.run
    dir := by rw [k _ (by decide) (by decide)]; exact h.dir
    right := by rw [eL, eR]; exact h.right
    left := by rw [eL]; exact h.left
    rim := by rw [eL]; exact h.rim
    hold := by rw [k _ (by decide) (by decide)]; exact h.hold
    lock := by rw [k _ (by decide) (by decide)]; exact h.lock
    area := by rw [k _ (by decide) (by decide)]; exact h.area
    size := by rw [k 0x754 (by decide) (by decide), k 0x714 (by decide) (by decide)]; exact h.size
    calm := by rw [k 0x70B (by decide) (by decide), k 0x746 (by decide) (by decide), k 0x747 (by decide) (by decide)]; exact h.calm }

/-- What is there at the enemies beside him. -/
structure Around (e : Ram) : Prop where
  world : World e
  sky : Known clearSky e
  slot : Known flagSlot e
  coins : Known slotCells e
  top : e 0xD4 = 0x30

/-- **Behind the tick.** -/
structure Hung (r r' : Ram) : Prop where
  own : Cling r r'
  world : World r'
  sky : Known clearSky r'
  /-- At `$A2` or lower the slide is over at once; above it the flag has moved already. -/
  ends : (0xA2 ≤ r' 0xCE ∧ r' 0x0E = 5) ∨ (r' 0xCE ≤ 0xA1 ∧ r' 0x0E = 4 ∧ Known flagSlot r' ∧ (r' 0xD4 = 0x31 ∨ r' 0xD4 = 0x32))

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
variable (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8)
include x f m r8

/-- **He has taken the pole**: at the enemies. -/
theorem Strides.hung (V : Rove r) (F : Stage r) (z6 : r 0x746 = 0) (coins : Known slotCells r) (D : ∀ a ∈ staged, s a = r a) (p : AtPost c.p.ram) (on : Holds c.p.ram) {t t' : Plain}
    (et : t.ram = c.p.ram) (hd : Held t t') (out : ∀ a, a < 0x800 → inRanges hitRanges a = false → t'.ram a = c.p.ram a) (ke : ∀ a, a ∈ all ∨ a ∈ staged → e a = t'.ram a) :
    Cling r e ∧ Around e := by
  have h := x.steered.same
  obtain ⟨si, so⟩ := f.site m r8 h x.moved p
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
  have rim := (f.rim m h (fun a ha => rfl)).edge
  have eC : (hc c.p.ram).L = (hc (moveRam s)).L := by simp only [hc, HC.L, x.moved.agree 0x71A (by decide), x.moved.agree 0x71C (by decide)]
  have shown : 0 ≤ Wide.dist c.p.ram ∧ Wide.dist c.p.ram ≤ 239 := by
    have k := (f.rim m h x.moved.agree).near
    have e : (hc c.p.ram).D = (hc c.p.ram).P - (hc c.p.ram).L := rfl
    have px : (hc c.p.ram).P.toNat = Push.px c.p.ram := px_at _
    have w := (hc c.p.ram).L.toNat_lt; have w' := (hc c.p.ram).P.toNat_lt
    have lo : 0xC00 ≤ Push.px c.p.ram := by unfold Push.px; rw [si.page]; exact Nat.le_add_right _ _
    rw [e, UInt16.toNat_sub, px] at k
    unfold Wide.dist
    omega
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
  have sn : Smb.Level.Surface.Round.Sane (readX (moveRam s)) := sane_moved s8 (by rw [h _ (by decide), (mem_dry m).2]; decide) (h.dry (mem_dry m).1).spring sp ed (by rw [h.left]; exact f.world) (h.inside f.inside)
    (fun _ _ => rfl) (V.alike h.alike).sane
  refine ⟨{
    climbs := (g (by decide)).trans hd.state
    rest := ⟨(g (by decide)).trans hd.stop.1, (g (by decide)).trans hd.stop.2⟩
    page := (g (by decide)).trans pl.1
    side := by rw [g (a := 0x33) (by decide), g (a := 0x86) (by decide)]; exact pl.2
    one := (g (by decide)).trans ((out _ (by decide) (by decide)).trans p.2)
    top := by rw [ce]; exact (on.probe near).1
    high := by rw [ce]; exact x.hold f m r8 V p on
    wait := (mv (by decide) (by decide)).trans (move_wait s)
    run := ?_
    dir := by rw [mv (a := 0x45) (by decide) (by decide)]; exact sn.md
    right := ?_
    left := ⟨u.toNat, hu, ?_⟩
    rim := by rw [eL, ← eC]; exact on.rim (near.imp_right fun a => ⟨a, straight_of world sky⟩) shown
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

/-- **At the enemies**: he goes on, or he holds the pole; and then everything is there. -/
structure AtH (n : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top c
  body : Has bodyC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  herd : Herd n n c.p.ram
  how : (∃ m, Right m c.p.ram) ∨ c.p.ram 0x0E = 4 ∧ Cling r c.p.ram ∧ Around c.p.ram

/-- **By the pole**: `post_side` with the cells `due`. -/
theorem Strides.post_hung (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (H : Herd n n r) (V : Rove r) (F : Stage r) (z6 : r 0x746 = 0) (coins : Known slotCells r)
    (D : ∀ a ∈ staged, s a = r a) (p : AtPost c.p.ram) : Thru late.spec [] c (AtH n r) := by
  obtain ⟨si, so⟩ := f.site m r8 x.steered.same x.moved p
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
    exact .inl (f.right m x.steered.same x.moved x.box sc e8 b1 (by omega) (by omega))
  | pole on held =>
    obtain ⟨t, t', et, et', k⟩ := held
    refine .inr ⟨by rw [kc _ (by decide), ← et']; exact k.routine, ?_⟩
    exact x.hung f m r8 V F z6 coins D p on et k (fun a l o => by rw [et']; exact hm a l o)
      (fun a ha => by rw [et']; exact ha.elim (a4 a) fun ha => a4' a (List.mem_append_right _ ha))

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ [0x0E, 0x6D, 0x86, 0x400]).all
    fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- **Above the screen** (`sky_side`). -/
theorem Strides.sky_hung (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (H : Herd n n r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936) (z : c.p.ram 0xB5 = 0) :
    Thru late.spec V c (AtH n r) := by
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
def HungEnd (r r' : Ram) : Prop := r' 0x0E = 4 ∨ r' 0x0E = 5 → Hung r r'
theorem HungEnd.of_ne {r' : Ram} (h : r' 0x0E ≠ 4 ∧ r' 0x0E ≠ 5) : HungEnd r r' := fun k => (k.elim h.1 h.2).elim
theorem HungEnd.out {r' : Ram} (o : Hits.Out r') : HungEnd r r' := by
  unfold Hits.Out at o
  exact .of_ne ⟨fun e => by rw [e] at o; exact absurd o (by decide), fun e => by rw [e] at o; exact absurd o (by decide)⟩

private theorem heights_in (a : 8 ≤ e 0xCE) (b : e 0xCE ≤ 0xA4) : (VS.set (Home.spread 0x08 0xA5)).mem (e 0xCE) = true := by
  have : ∀ v ∈ allBytes, 8 ≤ v → v ≤ 0xA4 → (VS.set (Home.spread 0x08 0xA5)).mem v = true := by native_decide
  exact this _ (Play.mem_allBytes _) a b
private theorem heights_high (a : 8 ≤ e 0xCE) (b : e 0xCE ≤ 0xA1) : (VS.set Home.heights).mem (e 0xCE) = true := by
  have : ∀ v ∈ allBytes, 8 ≤ v → v ≤ 0xA1 → (VS.set Home.heights).mem v = true := by native_decide
  exact this _ (Play.mem_allBytes _) a b

private theorem low_from (b : Has bodyC e) (does : e 0x0E = 4) (o : Cling r e) (low : 0xA2 ≤ e 0xCE) (w : Around e) : Has Home.lowFoes e := by
  refine Has.sort fun d hd => ?_
  simp only [List.mem_append] at hd
  rcases hd with ((((hd | hd) | hd) | hd) | hd) | hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, does]
    · simp [VS.mem, o.climbs]
    · have : ∀ v : UInt8, 0xA2 ≤ v → v ≤ 0xA4 → v = 0xA2 ∨ v = 0xA3 ∨ v = 0xA4 := by intro v; bv_decide
      rcases this _ low o.high with h | h | h <;> (dsimp only; rw [h]; decide)
    · simp [VS.mem, o.calm.1]
    · simp [VS.mem, o.calm.2.1]
    · simp [VS.mem, o.calm.2.2]
  · exact w.slot d hd
  · exact w.coins d hd
  · exact w.world.idle d hd
  · exact w.world.way d hd
  · exact b d hd

private theorem hang_from (b : Has bodyC e) (does : e 0x0E = 4) (o : Cling r e) (w : Around e) : Has Home.hangFoes e := by
  refine Has.sort fun d hd => ?_
  simp only [List.mem_append] at hd
  rcases hd with (((hd | hd) | hd) | hd) | hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, does]
    · simp [VS.mem, o.climbs]
    · exact heights_in o.top o.high
    · simp [VS.mem, o.calm.1]
    · simp [VS.mem, o.calm.2.1]
    · simp [VS.mem, o.calm.2.2]
  · exact w.coins d hd
  · exact w.world.idle d hd
  · exact w.sky d hd
  · exact b d hd

private theorem slid_from (b : Has bodyC e) (does : e 0x0E = 4) (o : Cling r e) (high : e 0xCE ≤ 0xA1) (w : Around e) : ∀ y ∈ Home.lastSlid, Has y.cells e := by
  intro y hy
  obtain rfl := List.mem_singleton.1 hy
  have i {a : UInt16} (h : (a, VS.set [0]) ∈ Home.idle) : (VS.set [0]).mem (e a) = true := w.world.idle _ h
  intro d hd
  simp only [midBox, List.mem_append] at hd
  rcases hd with ((hd | hd) | hd) | hd
  · have hd := mem_sorted hd
    simp only [List.mem_append] at hd
    rcases hd with (hd | hd) | hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · simp [VS.mem, does]
      · simp [VS.mem, o.climbs]
      · exact heights_high o.top high
      · exact i (by simp [Home.idle])
      · exact i (by simp [Home.idle])
    · exact w.slot d hd
    · exact w.coins d hd
  · exact b d (by simp only [bodyC, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; rcases hd with rfl | rfl | rfl | rfl <;> simp)
  · have hd := mem_sorted hd
    simp only [List.mem_append] at hd
    rcases hd with hd | hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact i (by simp [Home.idle])
      · exact i (by simp [Home.idle])
      · simp [VS.mem, o.calm.1]
      · simp [VS.mem, o.calm.2.1]
      · simp [VS.mem, o.calm.2.2]
    · rcases List.mem_append.1 (show d ∈ Home.way ++ Home.highRows from hd) with hd | hd
      · exact w.world.way d hd
      · exact w.sky d (List.mem_append_left _ hd)
  · obtain rfl := List.mem_singleton.1 hd
    exact b _ (by simp [bodyC])

/-- **From the enemies to the end of the frame.** -/
theorem AtH.ends (hn : n ≤ 401) (x : AtH n r c) : Thru late.spec V c (late.Ran HungEnd r) := by
  rcases x.how with ⟨m, g⟩ | ⟨does, how⟩
  · refine (Hits.half_path hn hn x.here x.body x.herd g).mono fun c2 P => ⟨P.here, P.flags, P.mem, P.two, fun i hi => (P.same i hi).trans (x.saved i hi), ?_⟩
    rcases P.rel.2.2 with o | ⟨e, _⟩
    · exact .out o
    · exact .of_ne (by rw [e]; decide)
  obtain ⟨o, w⟩ := how
  have half := (Thru.both (else_half (by omega) (.inr (.inl rfl)) x.here x.body x.herd does) (Home.sky_run x.here (hang_from x.body does o w) w.world.count) (List.mem_singleton.2 rfl)
    (fun _ R => R.here.pc) (fun _ x => x.1))
  by_cases low : 0xA2 ≤ c.p.ram 0xCE
  · refine (Thru.both half (Home.low_run x.here (low_from x.body does o low w) w.world) (List.mem_singleton.2 rfl) (fun _ R => R.1.here.pc) (fun _ x => x.1)).mono fun c2 ⟨⟨R, _, sk⟩, _, w', e5, own⟩ =>
      ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), fun _ => ⟨o.same own, w', fun d hd => ?_, .inl ⟨?_, e5⟩⟩⟩
    · rw [sk _ (List.mem_map.2 ⟨d, hd, rfl⟩)]; exact w.sky d hd
    · rw [own 0xCE (by decide) (by decide)]; exact low
  · have high : c.p.ram 0xCE ≤ 0xA1 := by revert low; generalize c.p.ram 0xCE = v; bv_decide
    have d4 := w.top
    refine (Thru.both half (Home.high_run x.here (slid_from x.body does o high w) w.world (by rw [d4]; decide)) (List.mem_singleton.2 rfl) (fun _ R => R.1.here.pc) (fun _ x => x.1)).mono
      fun c2 ⟨⟨R, _, sk⟩, _, w', fl, own⟩ => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), fun _ => ?_⟩
    have his : ∀ i ∈ gripCellsAt, i ≠ 0x0E → c2.p.ram i = c.p.ram i := fun i hi n => own i (Home.his_slid hi) (Home.grip_ne i hi) n
    refine ⟨o.same his, w', fun d hd => ?_, .inr ⟨?_, ?_⟩⟩
    · rw [sk _ (List.mem_map.2 ⟨d, hd, rfl⟩)]; exact w.sky d hd
    · rw [his 0xCE (by decide) (by decide)]; exact high
    · rcases fl with ⟨_, a, b⟩ | ⟨a, _⟩
      · refine ⟨a, fun d hd => ?_, by rw [d4] at b; exact b⟩
        have : c2.p.ram d.1 = c.p.ram d.1 := by
          simp only [flagSlot, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact own 0x14 (Home.slot_slid (by decide)) (by decide) (by decide)
          · exact own 0x1B (Home.slot_slid (by decide)) (by decide) (by decide)
        rw [this]; exact w.slot d hd
      · rw [d4] at a; exact absurd a (by decide)

/-- **The tick of any grab**, at any size: who holds the pole behind it is `Hung`. The premises are those of `stand_tick`, with `Stage` for `Front`. -/
theorem hang_tick {c c' : Plan.Core} {k : Nat} (hn : n ≤ 401) (E : Entry late.Between c) (play : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0) (w : Rested c.p.ram)
    (f : Fit8 c.p.ram) (V : Rove c.p.ram) (H : Herd n n c.p.ram) (lo : 770432 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 815232) (F : Stage c.p.ram) (un : Untouched c.p.ram)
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
  refine (stride_by stage_heads h' hf two m f.toFit7 e8 z z7).bind fun c1 k => ?_
  rcases k with k | ⟨s, x, D⟩
  · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .of_ne (by rw [k.1.same _ (all_cell (by decide)), e8]; decide)⟩
  have wh := f.moved m x.steered.same x.moved
  by_cases p : AtPost c1.p.ram
  · exact (x.post_hung f m e8 H V F z6 coins D p).bind fun c2 M => Thru.drop (M.ends hn)
  by_cases zero : c1.p.ram 0xB5 = 0
  · exact Thru.drop ((x.sky_hung f m H lo (by omega) zero).bind fun c2 M => M.ends hn)
  have one := (byte_two (f.low m e8 x.steered.same x.moved)).resolve_left zero
  have l : placeR c1.p.ram < 802816 := by
    rcases (by omega : placeR c1.p.ram < 802816 ∨ 802816 ≤ placeR c1.p.ram) with l | l
    · exact l
    · exact absurd ⟨⟨l, by omega⟩, one⟩ p
  have sh : Short c1.p.ram := ⟨by omega, l⟩
  exact Thru.drop ((Thru.both (x.short_side hn w H sh) (short_end x.here x.stack x.steer x.falls.state sh) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
    fun _ ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, .of_ne o.ne⟩)

/-- **From an interrupted Mario (`Frozen`: `$0E` = 9, `$A` or `$C`, and he is not moved) nobody takes the pole.** -/
theorem frozen_free {c c' : Plan.Core} {k : Nat} (E : Entry late.Between c) (un : Untouched c.p.ram) (t : Tick oneOne c k c') (play : c'.p.ram 0x772 = 3) (h100 : 100 ≤ count c.p.ram)
    (z : Smb.Level.Play.Idle.Frozen c.p.ram) : ¬ (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) := by
  rw [(late_frozen E un.timer.toTimed un.task t play h100 z).task]
  rcases z with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> decide

/-! ## The two starts -/

/-- **`LowAny`**: at `$A2` or lower, on the left. Of the premises behind the tick only the clocks are left. -/
theorem Hung.low_any {c' : Plan.Core} (h : Hung r c'.p.ram) (left : c'.p.ram 0x33 = 1) (entry : Entry last.Between c') (al : Aligned c') (up : c'.p.ram 0x759 = 0) (un : Untouched c'.p.ram)
    (low : 0xA2 ≤ c'.p.ram 0xCE) : Home.LowAny c' where
  entry := entry
  aligned := al
  up := up
  untouched := un
  auto d hd := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact Home.one_mem (h.ends.elim (·.2) fun k => (u8_absurd (UInt8.lt_of_le_of_lt k.1 (by decide)) low).elim)
    · exact Home.one_mem h.own.calm.1
    · exact Home.one_mem h.own.calm.2.1
    · exact Home.one_mem h.own.calm.2.2
  world := h.world
  sky := h.sky
  climbs := h.own.climbs
  rest := h.own.rest
  page := h.own.page
  place := h.own.side.elim (·.2) fun k => by rw [left] at k; exact absurd k.1 (by decide)
  face := left
  one := h.own.one
  height := ⟨UInt8.le_trans (by decide) low, h.own.high⟩
  wait := h.own.wait
  run := h.own.run
  hold := .inr h.own.hold
  lock := by rw [h.own.lock]; exact lock_in 0 (by decide)
  area := h.own.area
  dir := by
    have : ∀ v : UInt8, v ≤ 3 → v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by intro v; bv_decide
    simpa using this _ h.own.dir

/-- **`HighAny`**: above `$A2`, on the left, with the screen's left edge from `lo` to `hi`. -/
theorem Hung.high_any {c' : Plan.Core} {lo hi : UInt16} (h : Hung r c'.p.ram) (left : c'.p.ram 0x33 = 1) (entry : Entry last.Between c') (al : Aligned c') (up : c'.p.ram 0x759 = 0) (un : Untouched c'.p.ram)
    (high : c'.p.ram 0xCE < 0xA2) (screen : lo ≤ (hc c'.p.ram).L ∧ (hc c'.p.ram).L ≤ hi) : Home.HighAny lo hi (c'.p.ram 0xCE) c' := by
  obtain ⟨k1, k2, k3, k4⟩ := h.ends.resolve_left fun k => u8_absurd high k.1
  exact {
    entry := entry, aligned := al, untouched := un, up := up, engine := k2
    calm := fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact Home.one_mem h.own.calm.1
      · exact Home.one_mem h.own.calm.2.1
      · exact Home.one_mem h.own.calm.2.2
    world := h.world, sky := h.sky, climbs := h.own.climbs, rest := h.own.rest, page := h.own.page
    place := h.own.side.elim (·.2) fun k => by rw [left] at k; exact absurd k.1 (by decide)
    face := left, one := h.own.one, height := rfl, span := ⟨h.own.top, k1⟩, hold := .inr h.own.hold, lock := h.own.lock, area := h.own.area, slot := k3
    flag := by rcases k4 with k | k <;> rw [k] <;> decide
    run := h.own.run
    dir := by
      have : ∀ v : UInt8, v ≤ 3 → v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by intro v; bv_decide
      simpa using this _ h.own.dir
    edge := h.own.right, screen := screen }

/-- The screen's edge behind the tick, from the one in front of it. -/
theorem Hung.screen {r' : Ram} (h : Hung r r') {lo hi : UInt16} (a : lo ≤ (hc r).L) (b : (hc r).L.toNat + 3 ≤ hi.toNat) : lo ≤ (hc r').L ∧ (hc r').L ≤ hi := by
  obtain ⟨u, hu, e⟩ := h.own.left
  have a := UInt16.le_iff_toNat_le.1 a
  exact ⟨UInt16.le_iff_toNat_le.2 (by omega), UInt16.le_iff_toNat_le.2 (by omega)⟩

#print axioms Landed.low_any
#print axioms hang_tick
#print axioms frozen_free
#print axioms Hung.low_any
#print axioms Hung.high_any
end Smb.Level.Surface.Steer
