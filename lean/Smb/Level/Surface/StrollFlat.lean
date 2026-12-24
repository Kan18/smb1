import Smb.Level.Surface.StrollAny
import Smb.Level.Surface.StrollSink
import Smb.Level.Surface.StrollFeet
import Smb.Level.Surface.StrollClearHead
import Smb.Level.Surface.StrollClearTail
import Smb.Level.Surface.CastleStrideFrame

/-!
# A frame of the walk to the castle on the clear way

`clear_frame`: as `stroll_any`, from `Clear`: the tiles between the pole and the castle are known (`World`, `clearSky`), he is above the floor or on it, and his fall began at
rest. Then up to pixel 3264 the frame is paused or a step of `Stroll true 0`, and he is `Clear` again: **no wall, and no fall out of the screen**. His height, his size and `$747` are
still free, and so is the screen, but for its left edge, which has to be at `$B80` or further right.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (X readX stepX stopped raw source)

variable {r e s x y z q : Ram}

/-! ## Where he is -/

/-- **On the clear way**, above the floor or on it. -/
structure Clear (r : Ram) : Prop where
  amb : Ambling r
  seen : (hc r).D < 0xF0
  left : 0xB80 ≤ (hc r).L
  world : World r
  sky : Known clearSky r
  one : r 0xB5 = 1
  state : r 0x1D = 0 ∨ r 0x1D = 2
  fall : gentle (r 0x9F) (r 0x433) (r 0x70A) = true
  low : r 0xCE ≤ floorAt r
  rest : r 0xCE = floorAt r → r 0x9F = 0
  /-- On the pixel beside the block he goes to the right. -/
  beside : r 0x86 = 0x6D → 1 ≤ r 0x57 ∧ r 0x45 = 1

/-- The cells of `Clear` besides those of `Ambling`, the world and the map. -/
def clearOwn : List UInt16 := [0x6D, 0x86, 0x71A, 0x71C, 0xB5, 0x1D, 0x9F, 0x433, 0x70A, 0xCE, 0x57, 0x45]

theorem floor_same (h : e 0x86 = r 0x86) : floorAt e = floorAt r := by unfold floorAt; rw [h]

theorem Clear.same (h : Clear r) (amb : Ambling e) (k : ∀ a ∈ clearOwn, e a = r a) (w : ∀ a ∈ sceneCells, e a = r a) (m : ∀ a ∈ skyAt, e a = r a) : Clear e := by
  have p := same_place (e := e) (r := r) fun a ha => k a (by revert ha; revert a; decide)
  have f := floor_same (e := e) (r := r) (k _ (by decide))
  refine ⟨amb, by rw [p.2.2]; exact h.seen, by rw [p.2.1]; exact h.left, h.world.same w (k _ (by decide)), fun d hd => by rw [m _ (List.mem_map.2 ⟨d, hd, rfl⟩)]; exact h.sky d hd,
    (k _ (by decide)).trans h.one, by rw [k _ (by decide)]; exact h.state, by rw [k _ (by decide), k _ (by decide), k _ (by decide)]; exact h.fall,
    by rw [k _ (by decide), f]; exact h.low, fun t => ?_, fun t => ?_⟩
  · rw [k 0xCE (by decide), f] at t; rw [k _ (by decide)]; exact h.rest t
  · rw [k 0x86 (by decide)] at t; rw [k _ (by decide), k _ (by decide)]; exact h.beside t

/-- His page and pixel. -/
theorem pixel_of (lo : 0xC6B ≤ (hc r).P) (hi : (hc r).P ≤ 0xCC7) : r 0x6D = 0x0C ∧ 0xC00 + (r 0x86).toNat = (hc r).P.toNat := by
  have e := px_P (r := r)
  have q1 := UInt16.le_iff_toNat_le.1 lo
  have q2 := UInt16.le_iff_toNat_le.1 hi
  have c1 : (0xC6B : UInt16).toNat = 0xC6B := rfl
  have c2 : (0xCC7 : UInt16).toNat = 0xCC7 := rfl
  rw [← e] at q1 q2 ⊢
  unfold Push.px at q1 q2 ⊢
  have k1 := (r 0x86).toNat_lt
  have k2 := (r 0x6D).toNat_lt
  refine ⟨UInt8.toNat_inj.1 ?_, ?_⟩
  · show _ = 12
    omega
  · omega

theorem Clear.near (h : Clear r) (p : pace r < 3264 * 256) : (hc r).P < 0xCC0 :=
  clear_near _ h.amb.steer.shown h.amb.far h.amb.world (UInt32.lt_iff_toNat_lt.2 p)

/-! ## His movement -/

theorem scene_moves : ∀ a ∈ sceneCells, a ≠ 0x73D → a < 0x800 ∧ inRanges moveRanges a = false := by
  have : (sceneCells.all fun a => a == 0x73D || decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
  intro a ha n; simpa [n] using List.all_eq_true.1 this a ha
theorem sky_moves : ∀ a ∈ skyAt, a < 0x800 ∧ inRanges moveRanges a = false := by
  have : (skyAt.all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
theorem scene_due : (∀ a ∈ loaderCells, a ≠ 0x73D) ∧ (∀ d ∈ Home.way, d.1 ≠ 0x73D) ∧ ∀ d ∈ Home.idle, d.1 ∈ sceneCells ∧ d.1 ≠ 0x73D := by
  have h : ((loaderCells.all fun a => a != 0x73D) && (Home.way.all fun d => d.1 != 0x73D) && Home.idle.all fun d => sceneCells.contains d.1 && d.1 != 0x73D) = true := by native_decide
  simpa [and_assoc] using h

/-- Behind his movement, in front of the collision. -/
structure Landing (q y : Ram) : Prop where
  feet : OnFeet y
  world : World y
  sky : Known clearSky y
  seen : (hc y).D < 0xF0
  left : 0xB80 ≤ (hc y).L
  fall : gentle (y 0x9F) (y 0x433) (y 0x70A) = true
  beside : y 0x86 = 0x6D → 1 ≤ y 0x57 ∧ y 0x45 = 1

section
attribute [local irreducible] last clearSky clearMap way loaderCells

theorem Clear.moves (h : Clear q) (pad : q 0x6FC = 1) (dry : q 0x74E ≠ 0) (near : pace q < 3264 * 256) (st : Stepped q y) : Landing q y := by
  have hi := h.near near
  have ag := st.agree (steady st.dry h.amb.steer)
  obtain ⟨lock, hm⟩ := hc_auto (r := q) st.dry.spring h.amb.engine dry pad
  have hb := (agree_hc ag).trans hm
  obtain ⟨p1, p2, p3, p4, v28⟩ := auto_place h.amb pad dry (by omega) st
  obtain ⟨m1, m2⟩ := pixel_of (r := q) h.amb.far (by clear hb hm; generalize (hc q).P = u at *; bv_decide)
  obtain ⟨n1, n2⟩ := pixel_of p1 p2
  -- his speed
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := auto_cells q h.amb.engine dry pad
  have step := Smb.Bound.Opening33.read_raw (source q)
  rw [Stride.source_x, c1, c2, c3, c4, c5, c6, c7, c8, h.amb.run] at step
  have go : (hc q).P = 0xC6D → 1 ≤ speed q := fun t => by
    have t' : q 0x86 = 0x6D := by
      have t := congrArg UInt16.toNat t
      rw [← m2] at t
      refine UInt8.toNat_inj.1 ?_
      show _ = 0x6D
      have : (0xC6D : UInt16).toNat = 0xC6D := rfl
      omega
    obtain ⟨b1, b2⟩ := h.beside t'
    have := onward_goes (readX q) (q 0x1D) (q 0x490) (q 0x74E) h.amb.free h.amb.onward b1 b2
    rw [← step] at this; exact this
  have c := clear_c (hc q) (speed q) lock v28 h.amb.steer.edge h.amb.steer.shown h.amb.far h.seen h.left hi go
  simp only at c
  rw [← hb] at c
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := c
  have d1' := UInt16.le_iff_toNat_le.1 d1
  have d2' := UInt16.le_iff_toNat_le.1 d2
  have t2 : (0xCC2 : UInt16).toNat = 0xCC2 := rfl
  have p1' := UInt16.le_iff_toNat_le.1 p1
  have t1 : (0xC6B : UInt16).toNat = 0xC6B := rfl
  have q1' := UInt16.le_iff_toNat_le.1 h.amb.far
  have beside : y 0x86 = 0x6D → 1 ≤ y 0x57 ∧ y 0x45 = 1 := fun t => by
    have a : 1 ≤ (hc y).spd := d6 (UInt16.toNat_inj.1 (by rw [← n2, t]; rfl))
    have a' : 1 ≤ speed q := by
      rcases d7 with d7 | d7
      · rw [← d7]; exact a
      · rw [d7] at a; exact absurd a (by decide)
    refine ⟨a, ?_⟩
    have e45 : y 0x45 = (readX (moveRam q)).md := ag 0x45 (by decide)
    rw [e45, x_move]
    exact stopped_on _ _ a' v28
  -- his height
  obtain ⟨f1, f2, f3, f4⟩ := auto_sink h.amb.engine dry pad h.one (by
    have := h.low; unfold floorAt at this; split at this <;> (revert this; generalize q 0xCE = u; intro this; bv_decide)) h.fall h.state
  have a1 := ag 0xB5 (by decide); have a2 := ag 0x9F (by decide); have a3 := ag 0x433 (by decide); have a4 := ag 0x70A (by decide)
  have a5 := ag 0x1D (by decide); have a6 := ag 0xCE (by decide)
  rw [← a1] at f1; rw [← a2, ← a3, ← a4] at f2; rw [← a5] at f3; rw [← a6, ← a2] at f4
  have deep : y 0xCE ≤ floorAt q + 4 := by
    have l := h.low; have re := h.rest; have g4 := (gentle_rest h.fall).2
    have fl : floorAt q = 0xA0 ∨ floorAt q = 0xB0 := by unfold floorAt; split <;> simp
    revert l re g4 fl f4
    generalize floorAt q = F; generalize q 0xCE = c; generalize q 0x9F = w; generalize y 0xCE = c'; generalize y 0x9F = w'; generalize q 0x1D = t
    intro f4 l re g4 fl
    rcases f4 with ⟨_, rfl, _⟩ | rfl | rfl
    · bv_decide
    · by_cases E : c = F
      · rw [re E, E]; bv_decide
      · bv_decide
    · by_cases E : c = F
      · rw [re E, E]; bv_decide
      · bv_decide
  have onto : ∀ u : UInt8, 0x6B ≤ u.toNat → u.toNat ≤ 0xC2 → u ∈ onBlock ∨ u = 0x6D ∨ u ∈ beyond := by
    have all : ∀ i : Fin 256, 0x6B ≤ i.val → i.val ≤ 0xC2 → UInt8.ofNat i.val ∈ onBlock ∨ UInt8.ofNat i.val = 0x6D ∨ UInt8.ofNat i.val ∈ beyond := by native_decide
    intro u h1 h2
    have := all ⟨u.toNat, u.toNat_lt⟩ h1 h2
    simpa only [UInt8.ofNat_toNat] using this
  have wide : y 0xCE ≤ 0xB4 := by
    revert deep; unfold floorAt; split <;> (generalize y 0xCE = u; intro deep; bv_decide)
  have sky : Known clearSky y := fun d hd => by
    have := sky_moves d.1 (List.mem_map.2 ⟨d, hd, rfl⟩)
    rw [st.same _ this.1 this.2]; exact h.sky d hd
  -- the scroll goes no further than he
  obtain ⟨u, hu, u73, usc⟩ := move_both st.dry.spring h.amb.steer.speed h.amb.steer.edge
  have old {a : UInt16} (ha : a ∈ sceneCells) (n : a ≠ 0x73D) : y a = q a := st.same a (scene_moves a ha n).1 (scene_moves a ha n).2
  obtain ⟨k1, k2, k3⟩ := scene_due
  have hu := UInt8.le_iff_toNat_le.1 hu
  simp only [UInt8.reduceToNat] at hu
  have s1 : Scroll.screen y = (hc q).L.toNat + u.toNat := by
    have e1 : Scroll.screen y = Scroll.screen (moveRam q) := by unfold Scroll.screen; rw [ag 0x71A (by decide), ag 0x71C (by decide)]
    have l := UInt16.lt_iff_toNat_lt.1 (h.amb.near (by omega)).2
    have : (0xFF00 : UInt16).toNat = 0xFF00 := rfl
    rw [e1, usc, screen_left, Nat.mod_eq_of_lt (by omega)]
  have s2 : u.toNat ≤ (hc y).P.toNat - (hc q).P.toNat := by
    have a := UInt16.le_iff_toNat_le.1 d4
    rw [UInt16.toNat_sub_of_le _ _ d3, UInt16.toNat_sub_of_le _ _ d1, ← screen_left y, s1] at a
    omega
  have wy : World y := by
    refine ⟨fun d hd => ?_, fun d hd => ?_, by omega, ?_⟩
    · have i := k3 d hd
      rw [old i.1 i.2]; exact h.world.idle d hd
    · rw [old (way_in (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩))) (k2 d hd)]; exact h.world.way d hd
    · refine h.world.count.2.scrolled (u := u.toNat) (fun a ha => old (loader_in ha) (k1 a ha)) ?_ (by omega) (by omega)
      have := h.world.due
      rw [ag 0x73D (by decide), u73, UInt8.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have map : Known clearMap y := fun d hd => by
    have hd : d ∈ way ++ clearSky := by unfold clearMap at hd; exact hd
    exact (List.mem_append.1 hd).elim (wy.way d) (sky d)
  have y57 : y 0x57 ≤ 0x28 := by
    have : (hc y).spd ≤ 0x28 := by
      rcases d7 with d7 | d7 <;> rw [d7]
      · exact v28
      · decide
    exact this
  refine ⟨⟨n1, f1, by rw [f3]; exact h.state, (gentle_rest f2).2, y57, ?_, map⟩, wy, sky, d5, ?_, f2, beside⟩
  · rcases onto (y 0x86) (by omega) (by omega) with o | o | o
    · refine .inl ⟨o, ?_⟩
      have : ∀ u ∈ onBlock, u.toNat < 0x6D := by unfold onBlock; decide
      have o := this _ o
      have : floorAt q = 0xA0 := ite_eq_left (UInt8.lt_iff_toNat_lt.2 (show _ < 0x6D by omega))
      rw [this] at deep; exact deep
    · refine .inr (.inl ⟨o, (beside o).1, wide⟩)
    · exact .inr (.inr ⟨o, wide⟩)
  · exact UInt16.le_trans h.left d3

/-- Behind the collision he is above the floor, or on it. -/
theorem Landing.clear (l : Landing q y) (f : FeetStep y z) (amb : Ambling e) (k : ∀ a ∈ clearOwn, e a = z a) (w : World e) (m : Known clearSky e) : Clear e := by
  have o {a : UInt16} (ha : a ∈ ([0x6D, 0x86, 0x71A, 0x71C, 0x57, 0x45, 0x70A] : List UInt16)) : e a = y a := by
    have c : ∀ a ∈ ([0x6D, 0x86, 0x71A, 0x71C, 0x57, 0x45, 0x70A] : List UInt16), a ∈ clearOwn ∧ a < 0x800 ∧ inRanges footRanges a = false := by decide
    obtain ⟨c1, c2, c3⟩ := c a ha
    exact (k a c1).trans (f.same a c2 c3)
  have p := same_place (e := e) (r := y) fun a ha => o (by revert ha; revert a; decide)
  have fl := floor_same (e := e) (r := y) (o (by decide))
  have e1 := k 0x1D (by decide); have e2 := k 0x9F (by decide); have e3 := k 0x433 (by decide); have e4 := k 0xCE (by decide)
  refine ⟨amb, by rw [p.2.2]; exact l.seen, by rw [p.2.1]; exact l.left, w, m, (k _ (by decide)).trans f.one, ?_, ?_, ?_, ?_, fun t => ?_⟩
  · rw [e1]; rcases f.lands with ⟨t, _⟩ | ⟨t, _⟩ <;> rw [t] <;> simp
  · rw [e2, e3, o (a := 0x70A) (by decide)]
    rcases f.lands with ⟨_, _, t1, t2, _⟩ | ⟨_, _, t1, t2⟩ <;> rw [t1, t2]
    · exact l.fall
    · exact (gentle_rest l.fall).1
  · rw [e4, fl]
    rcases f.lands with ⟨_, t, _, _, lt⟩ | ⟨_, t, _⟩ <;> rw [t]
    · exact UInt8.le_of_lt lt
    · exact UInt8.le_refl _
  · rw [e4, fl, e2]
    rcases f.lands with ⟨_, t, _, _, lt⟩ | ⟨_, t, t1, _⟩
    · rw [t]; intro h; rw [h] at lt; exact absurd lt (UInt8.lt_irrefl _)
    · exact fun _ => t1
  · rw [o (a := 0x86) (by decide)] at t
    rw [o (a := 0x57) (by decide), o (a := 0x45) (by decide)]; exact l.beside t
end

/-! ## The frame's stations -/

def strideClear : Joint last := altJoint (autoJoint last last_auto) clearBands
def clearHeadJs : List (Station last) :=
  [(.must, pauseJoint last last_limits, clearHead), (.gate, masterJ, clearHead), (.must, strideClear, clearPast), (.must, feetJoint, clearPast)]
def clearTailJs : List (Station last) := [(.must, countJ, clearTail)]

theorem clear_kinds : last.Kinds clearWatch stClear (0xAEF6, lastClear) clearHead clearHeadJs clearTail clearTailJs where
  start := clear_start
  gate := ⟨_, clear_gate⟩
  head := ⟨_, clear_head⟩
  tail := ⟨_, clear_tail⟩
  within := clear_within
  ext := Area.routine last_loader
  low := last_low

theorem clear_watches : Watches clearHead := by
  have : (([0x747, 0x77F, 0x783, 0x789] : List UInt16).all fun a => clearHead.held.contains a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha

/-- All that `Clear` speaks of is followed. -/
theorem clear_cells {a : UInt16} (h : a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt) :
    a ∈ clearHead.held ∧ a ∈ clearPast.held ∧ a < 0x800 ∧ inRanges masterRanges a = false ∧ a ≠ 0x1ED ∧ a ≠ 0x1EE := by
  have : ((clearOwn ++ (sceneCells ++ skyAt)).all fun a => clearHead.held.contains a && clearPast.held.contains a && decide (a < 0x800) && !inRanges masterRanges a &&
    a != 0x1ED && a != 0x1EE) = true := by native_decide
  simpa [and_assoc] using List.all_eq_true.1 this a (by simpa using h)
theorem stroll_cells : (∀ a ∈ strollHead.held, a ∈ clearHead.held) ∧ (∀ a ∈ strollTail.held, a ∈ clearTail.held ∧ a < 0x800 ∧ inRanges loadRanges a = false) ∧
    ∀ a ∈ strollPast.held, a ∈ clearPast.held ∧ a < 0x800 ∧ inRanges footRanges a = false := by
  have h : ((strollHead.held.all fun a => clearHead.held.contains a) && (strollTail.held.all fun a => clearTail.held.contains a && decide (a < 0x800) && !inRanges loadRanges a) &&
    strollPast.held.all fun a => clearPast.held.contains a && decide (a < 0x800) && !inRanges footRanges a) = true := by native_decide
  simpa [and_assoc] using h
/-- What the second half keeps of them. -/
theorem clear_kept : (∀ a ∈ clearOwn, a ∈ clearTail.held ∧ a < 0x800 ∧ inRanges loadRanges a = false) ∧ (∀ a ∈ skyAt, a ∈ clearTail.held ∧ a < 0x800 ∧ inRanges loadRanges a = false) ∧
    ∀ a ∈ wayHeld, a ∈ clearTail.held := by
  have h : ((clearOwn.all fun a => clearTail.held.contains a && decide (a < 0x800) && !inRanges loadRanges a) &&
    (skyAt.all fun a => clearTail.held.contains a && decide (a < 0x800) && !inRanges loadRanges a) && wayHeld.all fun a => clearTail.held.contains a) = true := by native_decide
  simpa [and_assoc] using h

section
attribute [local irreducible] last clearSky clearMap way loaderCells skyAt

theorem Landing.same (l : Landing q y) (k : ∀ a, a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt → z a = y a) (m : ∀ d ∈ clearSky, d.1 ∈ skyAt) : Landing q z := by
  have o {a : UInt16} (h : a ∈ clearOwn) : z a = y a := k a (.inl h)
  have p := same_place (e := z) (r := y) fun a ha => o (by revert ha; revert a; decide)
  have w : World z := l.world.same (fun a ha => k a (.inr (.inl ha))) (o (by decide))
  have sky : Known clearSky z := fun d hd => by rw [k _ (.inr (.inr (m d hd)))]; exact l.sky d hd
  have map : Known clearMap z := fun d hd => by
    have hd : d ∈ way ++ clearSky := by unfold clearMap at hd; exact hd
    exact (List.mem_append.1 hd).elim (w.way d) (sky d)
  have f := l.feet
  refine ⟨⟨(o (by decide)).trans f.page, (o (by decide)).trans f.one, by rw [o (by decide)]; exact f.state, by rw [o (by decide)]; exact f.fall, by rw [o (by decide)]; exact f.pace, ?_, map⟩,
    w, sky, by rw [p.2.2]; exact l.seen, by rw [p.2.1]; exact l.left, by rw [o (by decide), o (by decide), o (by decide)]; exact l.fall, ?_⟩
  · rw [o (a := 0x86) (by decide), o (a := 0xCE) (by decide), o (a := 0x57) (by decide)]; exact f.spot
  · rw [o (a := 0x86) (by decide), o (a := 0x45) (by decide), o (a := 0x57) (by decide)]; exact l.beside

/-- From the start of the frame to the enemies. -/
structure Flat (r s : Ram) : Prop where
  step : ∃ q x y p z, (∀ i, i ≠ 0x1ED → i ≠ 0x1EE → q i = x i) ∧ FreeDown clearHead r x ∧ Autoed x y ∧ Landing q p ∧ clearPast.Still y p ∧ FeetStep p z ∧ clearPast.Still z s

/-- In front of the collision. -/
theorem Clear.lands (h : Clear r) (near : pace r < 3264 * 256) (dry : r 0x74E ≠ 0) (down : FreeDown clearHead r x) (auto : Autoed x y) :
    ∃ q, (∀ i, i ≠ 0x1ED → i ≠ 0x1EE → q i = x i) ∧ Landing q y := by
  have down' : FreeDown strollHead r x := ⟨down.tick, down.side, fun a ha => down.same a (stroll_cells.1 a ha)⟩
  obtain ⟨q, qx, stp, old, clock, xq, paceq, sq, hq, pad, dq, nq⟩ := start down' auto h.amb (by omega) dry
  have k {a : UInt16} (ha : a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt) : q a = r a := by
    obtain ⟨c1, _, c3, c4, c5, c6⟩ := clear_cells ha
    exact (qx a c5 c6).trans (down.same a c1 c3 c4)
  have cq := h.same hq (fun a ha => k (.inl ha)) (fun a ha => k (.inr (.inl ha))) fun a ha => k (.inr (.inr ha))
  exact ⟨q, qx, cq.moves pad dq (by rw [paceq]; exact near) stp⟩

theorem odds_mem {v : UInt8} (o : v &&& 1 = 1) : odds.mem v = true := by
  have all : ∀ i : Fin 256, UInt8.ofNat i.val &&& 1 = 1 → odds.mem (UInt8.ofNat i.val) = true := by native_decide
  have a := all ⟨v.toNat, v.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at a
  exact a o

/-- Behind his movement he is in one of the three bands. -/
theorem Clear.band (h : Clear r) (near : pace r < 3264 * 256) (dry : r 0x74E ≠ 0) (down : FreeDown clearHead r x) (auto : Autoed x y) :
    ∃ l ∈ clearBands, ∀ d ∈ l, d.2.mem (y d.1) = true := by
  obtain ⟨_, _, l⟩ := h.lands near dry down auto
  have down' : FreeDown strollHead r x := ⟨down.tick, down.side, fun a ha => down.same a (stroll_cells.1 a ha)⟩
  obtain ⟨q, qx, stp, old, clock, xq, paceq, sq, hq, pad, dq, nq⟩ := start down' auto h.amb (by omega) dry
  obtain ⟨a1, a2, a3⟩ := auto_pads hq.engine dq pad
  have ag := stp.agree (steady stp.dry sq)
  have b1 : y 0x0A = 0 := (ag _ (by decide)).trans a1
  have b2 : y 0x0B = 0 := (ag _ (by decide)).trans a2
  have b3 : y 0x0C = 1 := (ag _ (by decide)).trans a3
  have b4 : odds.mem (y 0x490) = true := odds_mem (by rw [stp.same _ (by decide) (by decide), old (by decide) (by decide)]; exact h.amb.free)
  have b5 : (VS.set [0, 1, 2]).mem (y 0x1D) = true := by rcases l.feet.state with k | k <;> rw [k] <;> decide
  have at_ (p : List UInt8) (hp : y 0x86 ∈ p) : ∀ d ∈ clearAt p, d.2.mem (y d.1) = true := by
    have e : clearAt p = [(0x490, odds), (0x0A, .set [0]), (0x0B, .set [0]), (0x0C, .set [1]), (0x1D, .set [0, 1, 2]), (0x6D, .set [0x0C]), (0x86, .set p)] := by
      simp [clearAt, reachAt]
    intro d hd
    rw [e] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact b4
    · exact one_mem b1
    · exact one_mem b2
    · exact one_mem b3
    · exact b5
    · exact one_mem l.feet.page
    · simpa [VS.mem] using hp
  rcases l.feet.spot with k | k | k
  · exact ⟨_, List.mem_cons_self .., at_ _ k.1⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), at_ _ (by simp [k.1])⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), at_ _ k.1⟩

theorem sky_in : ∀ d ∈ clearSky, d.1 ∈ skyAt := fun d hd => by unfold skyAt; exact List.mem_map.2 ⟨d, hd, rfl⟩

theorem Clear.goes (h : Clear r) (near : pace r < 3264 * 256) (dry : r 0x74E ≠ 0) (t : Trip false true clearHead (effs2 clearHeadJs) r s) : Flat r s := by
  obtain ⟨a, b, s1, k, t⟩ := t.must
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s2, down, t⟩
  · cases t.1
  · cases t.2.1
  obtain ⟨x, y, s3, auto, t⟩ := t.must
  obtain ⟨p, z, s4, feet, t⟩ := t.must
  have down' := FreeDown.of clear_watches (s1.trans s2) down s3
  obtain ⟨q, qx, l⟩ := h.lands near dry down' auto
  exact ⟨q, x, y, p, z, qx, down', auto, l.same (fun a ha => s4.1 a (clear_cells ha).2.1) sky_in, s4, feet, t.2⟩

theorem clear_halt (t : Trip true false clearHead (effs2 clearHeadJs) r e) : clearHead.Still r e := by
  obtain ⟨a, b, s, k, t⟩ := t.must
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s', down, t⟩
  · cases t.1
  · exact s.trans t.2.2
  obtain ⟨x, y, s3, _, t⟩ := t.must
  obtain ⟨p, z, s4, _, t⟩ := t.must
  cases t.1

/-- It is one of the frames of `stroll_any`. -/
theorem Flat.went (f : Flat r s) : Went r s := by
  obtain ⟨q, x, y, p, z, qx, down, auto, l, s1, feet, s2⟩ := f
  have his {a : UInt16} (h : a ∈ ([0x0E, 0x1D, 0x9F, 0x433] : List UInt16)) : s a = z a ∧ p a = y a := by
    have : (([0x0E, 0x1D, 0x9F, 0x433] : List UInt16).all fun a => clearPast.held.contains a) = true := by native_decide
    have := List.all_eq_true.1 this a h
    exact ⟨s2.1 a (by simpa using this), s1.1 a (by simpa using this)⟩
  refine ⟨x, y, s, s, ⟨down.tick, down.side, fun a ha => down.same a (stroll_cells.1 a ha)⟩, auto, ⟨fun a ha => ?_, fun c hc => ?_⟩, .inl rfl, fun _ => .inl rfl, fun _ _ _ => rfl,
    fun _ _ => .inl rfl⟩
  · obtain ⟨c1, c2, c3⟩ := stroll_cells.2.2 a ha
    exact (s2.1 a c1).trans ((feet.same a c2 c3).trans (s1.1 a c1))
  · have a1 := his (a := 0x0E) (by decide); have a2 := his (a := 0x1D) (by decide); have a3 := his (a := 0x9F) (by decide); have a4 := his (a := 0x433) (by decide)
    simp only [strollPast, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · refine .inr ?_
      show (VS.set [5, 6]).mem (s 0x0E) = true
      rw [a1.1, feet.engine]; decide
    · rcases feet.lands with ⟨_, _, t, _⟩ | ⟨_, _, t, _⟩
      · exact .inl (a3.1.trans (t.trans a3.2))
      · refine .inr ?_
        show (VS.set [0, 1, 0xFC, 0xFE]).mem (s 0x9F) = true
        rw [a3.1, t]; decide
    · rcases feet.lands with ⟨_, _, _, t, _⟩ | ⟨_, _, _, t⟩
      · exact .inl (a4.1.trans (t.trans a4.2))
      · refine .inr ?_
        show (VS.set [0]).mem (s 0x433) = true
        rw [a4.1, t]; decide
    · refine .inr ?_
      show (VS.set [0, 1, 2]).mem (s 0x1D) = true
      rcases feet.lands with ⟨t, _⟩ | ⟨t, _⟩ <;> rw [a2.1, t] <;> decide

/-- The world behind the collision. -/
theorem Flat.world (f : Flat r s) : World s ∧ Known clearSky s := by
  obtain ⟨q, x, y, p, z, qx, down, auto, l, s1, feet, s2⟩ := f
  have free : ∀ a, a ∈ sceneCells ∨ a ∈ skyAt → a < 0x800 ∧ inRanges footRanges a = false := by
    have : ((sceneCells ++ skyAt).all fun a => decide (a < 0x800) && !inRanges footRanges a) = true := by native_decide
    intro a ha; simpa using List.all_eq_true.1 this a (by simpa using ha)
  have k {a : UInt16} (h : a ∈ sceneCells ∨ a ∈ skyAt) : s a = p a := (s2.1 a (clear_cells (.inr h)).2.1).trans (feet.same a (free a h).1 (free a h).2)
  exact ⟨l.world.same (fun a ha => k (.inl ha)) ((s2.1 _ (clear_cells (.inl (by decide))).2.1).trans (feet.same _ (by decide) (by decide))),
    fun d hd => by rw [k (.inr (sky_in d hd))]; exact l.sky d hd⟩

/-- **The second half** keeps his cells and the world. -/
theorem clear_keeps (h : World s) (m : Known clearSky s) (t : Trip true true clearTail (effs2 clearTailJs) s e) :
    (∀ i, i ∈ clearOwn ∨ i ∈ strollTail.held → e i = s i) ∧ World e ∧ Known clearSky e := by
  obtain ⟨u, v, s1, j, t⟩ := t.must
  have j : MapStep u v := j
  have s2 : clearTail.Still v e := t.2
  have k1 : ∀ a ∈ wayHeld, u a = s a := fun a ha => s1.1 a (clear_kept.2.2 a ha)
  have k2 : ∀ a ∈ wayHeld, e a = v a := fun a ha => s2.1 a (clear_kept.2.2 a ha)
  have through {a : UInt16} (c : a ∈ clearTail.held ∧ a < 0x800 ∧ inRanges loadRanges a = false) : e a = s a :=
    (s2.1 a c.1).trans ((j.same a c.2.1 c.2.2).trans (s1.1 a c.1))
  have spare {l : Cells} (h : (l.all fun d => decide (d.1 < 0x800) && !inRanges loadRanges d.1) = true) : ∀ d ∈ l, v d.1 = u d.1 := by
    intro d hd
    have := List.all_eq_true.1 h d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact j.same _ this.1 this.2
  refine ⟨fun i hi => hi.elim (fun h => through (clear_kept.1 i h)) fun h => through (stroll_cells.2.1 i h), ⟨?_, ?_, ?_⟩, fun d hd => ?_⟩
  · intro d hd
    rcases List.mem_append.1 (show d ∈ ([(0x26, .set [0]), (0x27, .set [0])] : Cells) ++ [(0x3EC, .set [0]), (0x3ED, .set [0])] from hd) with hd' | hd'
    · have x1 : d.2.mem (u d.1) = true := loose_mem s1.2 hd' (h.idle d hd)
      have x2 : d.2.mem (v d.1) = true := by rw [spare idle_spare d hd]; exact x1
      exact loose_mem s2.2 hd' x2
    · have c : d.1 ∈ wayHeld := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
        rcases hd' with rfl | rfl <;> simp [wayHeld]
      rw [k2 _ c, spare idle_spare d hd, k1 _ c]; exact h.idle d hd
  · refine way_same (r := v) (fun d hd => ?_) k2
    rw [spare way_spare d hd]
    exact way_same h.way k1 d hd
  · exact j.goes.keep (fun a ha => k2 a (List.mem_append_left _ (List.mem_append_right _ ha))) (k2 _ (by simp [wayHeld])) (s2.1 _ (clear_kept.1 _ (by decide)).1)
  · rw [through (clear_kept.2.1 _ (sky_in d hd))]; exact m d hd

theorem clear_knows (k : Knows lastClear s) : s 0x746 = 0 := by
  obtain ⟨b, hb, k⟩ := k
  rw [List.mem_singleton.1 hb] at k
  have in_ : ((midBox (sorted ((0x0E, .set [5]) :: (0x26, .set [0]) :: (0x27, .set [0]) :: slotCells))
    (sorted ([(0x490, odds), (0x3EC, .set [0]), (0x3ED, .set [0]), (0x70B, .set [0]), (0x746, .set [0])] ++ clearMap))).cells.any fun d =>
      d.1 == 0x746 && allBytes.all fun u => !d.2.mem u || u == 0) = true := by native_decide
  obtain ⟨d, hd, e⟩ := List.any_eq_true.1 in_
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  have m := k d hd
  rw [e.1] at m
  have := List.all_eq_true.1 e.2 (s 0x746) (Abs.mem_allBytes _)
  simpa [m] using this

/-- **What a frame on the clear way does.** -/
inductive Cleared (r e : Ram) : Prop
  | paused : (∀ a ∈ strollTail.held, e a = r a) → Clear e → Cleared r e
  | moved : MasterTick r e → Stroll true 0 (stroller 0 r) (stroller 0 e) → Clear e → Cleared r e

/-- **One frame of the walk to the castle on the clear way.** -/
theorem clear_frame {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (auto : c.p.ram 0x70B = 0) (h : Clear c.p.ram)
    (near : pace c.p.ram < 3264 * 256) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ r 0x759 = c.p.ram 0x759 ∧ r 0x70B = 0 ∧ Cleared c.p.ram r) c' := by
  have dry := Halt.last_dry _ he.ram.mem
  have needs : Needs2 clearHead clearHeadJs c.p.ram := by
    refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
    have e : b = a := e
    subst e
    refine ⟨fun e => (by cases e), fun p s' => ⟨trivial, fun d down => ?_⟩⟩
    refine ⟨fun e => (by cases e), fun x s3 => ⟨⟨trivial, fun y _ w => h.band near dry (.of clear_watches (s.trans s') down s3) w⟩, fun y w => ⟨fun e => (by cases e), fun p s4 => ⟨?_, fun _ _ => trivial⟩⟩⟩⟩
    · obtain ⟨q, _, l⟩ := h.lands near dry (.of clear_watches (s.trans s') down s3) w
      exact (l.same (fun a ha => s4.1 a (clear_cells ha).2.1) sky_in).feet
  have x := clear_kinds.route he (fun d hd => ?_) needs fun s _ _ t => ?_
  rotate_left
  · rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · simp only [stStroll, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | hd | rfl | rfl
        · exact one_mem h.amb.engine
        · exact coins d hd
        · exact one_mem auto
        · exact one_mem h.amb.task
      · exact h.world.idle d hd
    · have hd : d ∈ way ++ clearSky := by unfold clearMap at hd; exact hd
      exact (List.mem_append.1 hd).elim (h.world.way d) (h.sky d)
  · obtain ⟨w, _⟩ := (h.goes near dry t).world
    refine ⟨fun e => (by cases e), fun a st => ⟨?_, fun _ _ => trivial⟩⟩
    exact w.count.keep (fun a ha => st.1 a (clear_kept.2.2 _ (List.mem_append_left _ (List.mem_append_right _ ha)))) (st.1 _ (clear_kept.2.2 _ (by simp [wayHeld])))
      (st.1 _ (clear_kept.1 _ (by decide)).1)
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  refine ⟨n1, { e with ram := ⟨e.ram.1, ?_⟩ }⟩
  rcases e.ram.2 with t | ⟨s1, k, t, t'⟩
  · have st := (clear_halt t).1
    have old {a : UInt16} (ha : a ∈ strollHead.held) := st a (stroll_cells.1 a ha)
    have own {a : UInt16} (ha : a ∈ clearOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt) := st a (clear_cells ha).1
    exact ⟨old (by decide), (old (by decide)).trans auto, .paused (fun a ha => old (by revert ha; revert a; decide))
      (h.same (h.amb.same fun a ha => old ha) (fun a ha => own (.inl ha)) (fun a ha => own (.inr (.inl ha))) fun a ha => own (.inr (.inr ha)))⟩
  · have f := h.goes near dry t
    obtain ⟨w, m⟩ := f.world
    obtain ⟨held, we, me⟩ := clear_keeps w m t'
    have d := (f.went.tail fun a ha => held a (.inr (by revert ha; revert a; decide))).done h.amb (by omega) dry
    obtain ⟨q, x, y, p, z, qx, down, au, l, _, feet, st⟩ := f
    have g {a : UInt16} (ha : a ∈ ([0x0E, 0x490] : List UInt16)) : c'.p.ram a = z a := by
      have : (([0x0E, 0x490] : List UInt16).all fun a => clearPast.held.contains a && strollTail.held.contains a) = true := by native_decide
      have := List.all_eq_true.1 this a ha
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
      exact (held a (.inr this.2)).trans (st.1 a this.1)
    have free : c'.p.ram 0x490 &&& 1 = 1 := by rw [g (by decide)]; exact feet.free
    obtain ⟨p1, p2, p3⟩ := d.place free
    have amb : Ambling c'.p.ram := ⟨(g (by decide)).trans feet.engine, d.steer, (held _ (.inr (by decide))).trans (clear_knows k), free, d.run, d.onward, p1, p2, p3⟩
    exact ⟨d.time, d.joy.trans auto, .moved d.tick d.stroll (l.clear feet amb (fun a ha => (held a (.inl ha)).trans (st.1 a (clear_cells (.inl ha)).2.1)) we me)⟩
end

#print axioms clear_frame
end Smb.Level.Surface.Home
