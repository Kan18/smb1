import Smb.Level.Surface.StrollHeldTables
import Smb.Level.Surface.StrollPoleFrame

/-!
# Held at the pole by the screen: his routine and the collision as joints

`Held l`: `$0E` = 5, the scroll locked, the screen's left edge at `$B00 + l` with `l` from `$6B` to `$7B`, and he hangs on the pole (`Clasp`), or is off it, above the base block or on
it, no further than 239 pixels from the edge (`Slack`). `heldJoint`: his routine, by the tables if he hangs, and as the function `moveRam` if not. `heldFeetJoint`: the collision.
Nothing is asked of his size, of `$747` or of `$783`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Map (Known)
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.SpeedPlay (mvC scC mvConc hc_relApply hc_scroll hc_ctrl2Apply hc_mvConc hc_xPhysApply)
open Smb.Bound.Opening33 (X readX stepX stopped raw source)
open Smb.Model.Play

variable {r e x y z q : Ram} {l : Nat}

/-! ## Where he is -/

/-- He hangs on the pole. -/
structure Clasp (l : Nat) (r : Ram) : Prop where
  state : r 0x1D = 3
  rest : r 0x57 = 0 ∧ r 0x705 = 0
  free : r 0x490 = 0xFD ∨ r 0x490 = 0xFF
  place : ∃ p : UInt8 × UInt8, (l, p) ∈ heldSpots ∧ At5 r p

/-- He is off the pole: he falls, or stands on the base block. -/
structure Slack (l : Nat) (r : Ram) : Prop where
  state : r 0x1D = 0 ∨ r 0x1D = 2
  pace : r 0x57 ≤ 0x28
  face : r 0x33 = 1 ∨ r 0x33 = 2
  free : r 0x490 &&& 1 = 1
  plat : r 0x3A1 = 0
  fall : gentle (r 0x9F) (r 0x433) (r 0x70A) = true
  low : r 0xCE ≤ 0xA0
  rest : r 0xCE = 0xA0 → r 0x9F = 0
  spot : 0x5A ≤ r 0x86 ∧ (r 0x86).toNat + 0x11 ≤ l

/-- **Held at the pole by the screen's right side**, for good. -/
structure Held (l : Nat) (r : Ram) : Prop where
  engine : r 0x0E = 5
  task : r 0x746 = 0
  page : r 0x6D = 0x0C
  one : r 0xB5 = 1
  size : r 0x70B = 0
  area : r 0x74E = 1
  lock : r 0x723 ∈ locks
  screen : l ∈ heldEdges ∧ Known (heldEdge l) r
  height : 0x45 ≤ r 0xCE ∧ r 0xCE ≤ 0xA4
  side : r 0x789 ≤ 0x18
  world : World r
  sky : Known clearSky r
  way : Clasp l r ∨ Slack l r

/-- The cells of `Held` besides `$789`, the world and the map. -/
def heldOwn : List UInt16 := [0x0E, 0x746, 0x6D, 0xB5, 0x70B, 0x723, 0x71A, 0x71B, 0x71C, 0x71D, 0xCE, 0x1D, 0x57, 0x705, 0x490, 0x86, 0x33, 0x3A1, 0x9F, 0x433, 0x70A]

theorem edge_at (h : Known (heldEdge l) r) : r 0x71A = 0x0B ∧ r 0x71B = 0x0C ∧ r 0x71C = l.toUInt8 ∧ r 0x71D = (l - 1).toUInt8 :=
  ⟨one_of h (by simp [heldEdge]), one_of h (by simp [heldEdge]), one_of h (by simp [heldEdge]), one_of h (by simp [heldEdge])⟩
theorem edge_same (h : Known (heldEdge l) r) (k : ∀ a ∈ ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16), e a = r a) : Known (heldEdge l) e := fun d hd => by
  have : d.1 ∈ ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16) := by
    simp only [heldEdge, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp
  rw [k _ this]; exact h d hd
theorem edge_num : ∀ l ∈ heldEdges, 0x6B ≤ l.toUInt8 ∧ l.toUInt8 ≤ 0x7B ∧ (l - 1).toUInt8 = l.toUInt8 - 1 ∧ 0x6B ≤ l ∧ l ≤ 0x7B := by native_decide
theorem edge_far : ∀ l ∈ heldEdges, ∀ u ∈ allBytes, u ≤ l.toUInt8 - 0x11 ↔ u.toNat + 0x11 ≤ l := by native_decide

section
attribute [local irreducible] last clearSky clearMap way loaderCells skyAt

theorem Held.same (h : Held l r) (k : ∀ a ∈ heldOwn, e a = r a) (w : ∀ a, a ∈ sceneCells ∨ a ∈ skyAt → e a = r a) (side : e 0x789 ≤ 0x18) : Held l e := by
  have k {a : UInt16} (m : a ∈ heldOwn) := k a m
  refine ⟨(k (by decide)).trans h.engine, (k (by decide)).trans h.task, (k (by decide)).trans h.page, (k (by decide)).trans h.one, (k (by decide)).trans h.size, (w _ (.inl area_in)).trans h.area, by rw [k (by decide)]; exact h.lock,
    ⟨h.screen.1, edge_same h.screen.2 fun a ha => k (by revert ha; revert a; decide)⟩, by rw [k (by decide)]; exact h.height, side,
    h.world.same (fun a ha => w a (.inl ha)) (k (by decide)), fun d hd => by rw [w _ (.inr (sky_in d hd))]; exact h.sky d hd, ?_⟩
  refine h.way.imp (fun g => ?_) fun g => ?_
  · refine ⟨(k (by decide)).trans g.state, ⟨(k (by decide)).trans g.rest.1, (k (by decide)).trans g.rest.2⟩, by rw [k (by decide)]; exact g.free, ?_⟩
    obtain ⟨p, hp, a, b⟩ := g.place
    exact ⟨p, hp, (k (by decide)).trans a, (k (by decide)).trans b⟩
  · refine ⟨by rw [k (by decide)]; exact g.state, by rw [k (by decide)]; exact g.pace, by rw [k (by decide)]; exact g.face, by rw [k (by decide)]; exact g.free, (k (by decide)).trans g.plat, ?_, ?_, ?_, ?_⟩
    · rw [k (a := 0x9F) (by decide), k (a := 0x433) (by decide), k (a := 0x70A) (by decide)]; exact g.fall
    · rw [k (by decide)]; exact g.low
    · rw [k (a := 0xCE) (by decide), k (a := 0x9F) (by decide)]; exact g.rest
    · rw [k (by decide)]; exact g.spot
end

/-! ## Behind his routine -/

/-- In front of the collision. -/
structure Behind (l : Nat) (y : Ram) : Prop where
  page : y 0x6D = 0x0C
  one : y 0xB5 = 1
  size : y 0x70B = 0
  lock : y 0x723 ∈ locks
  screen : l ∈ heldEdges ∧ Known (heldEdge l) y
  state : y 0x1D ∈ heldStates
  face : y 0x33 = 1 ∨ y 0x33 = 2
  pace : y 0x57 ≤ 0x28
  plat : y 0x3A1 = 0
  fall : gentle (y 0x9F) (y 0x433) (y 0x70A) = true
  height : 0x45 ≤ y 0xCE ∧ y 0xCE ≤ 0xA4
  side : y 0x789 ≤ 0x18
  /-- At `$C59` he faces right, as he did in front of his routine. -/
  spot : (y 0x86 = 0x59 ∧ y 0x33 = 1 ∨ 0x5A ≤ y 0x86) ∧ (y 0x86).toNat + 0x11 ≤ l
  world : World y
  sky : Known clearSky y

def behindOwn : List UInt16 := 0x789 :: heldOwn

theorem Behind.near (h : Behind l y) : 0x59 ≤ y 0x86 ∧ y 0x86 ≤ 0x6A := by
  have n := (edge_num l h.screen.1).2.2.2.2
  have b := h.spot.2
  refine ⟨?_, UInt8.le_iff_toNat_le.2 (show _ ≤ 0x6A by omega)⟩
  rcases h.spot.1 with ⟨a, _⟩ | a
  · rw [a]; decide
  · exact UInt8.le_trans (by decide) a

/-- With the screen's left edge known, the lock on and Right held: he does not go back, and he goes no further than 239 pixels from the edge. -/
theorem slack_c (a : HC) (v lock : UInt8) (ok : v ≤ 0x28) (pg : a.pg = 0x0C) (lp : a.lp = 0x0B) (rp : a.rp = 0x0C) (l1 : 0x6B ≤ a.lx) (l2 : a.lx ≤ 0x7B) (rx : a.rx = a.lx - 1)
    (pl : a.plat = 0) (lk : lock ≠ 0) (lo : 0x5A ≤ a.px) (hi : a.px ≤ a.lx - 0x11) :
    let b := scC (mvC a v) lock 1
    b.pg = 0x0C ∧ 0x5A ≤ b.px ∧ b.px ≤ a.lx - 0x11 ∧ b.lp = a.lp ∧ b.lx = a.lx ∧ b.rp = a.rp ∧ b.rx = a.rx ∧ b.plat = 0 ∧ (b.spd = v ∨ b.spd = 0) := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only at *
  simp only [scC, mvC, movePlayerHorizontally, HC.P, HC.L, HC.R, Smb.Bound.SpeedLink.pos16]
  bv_decide

theorem slack_shown (a : HC) (pg : a.pg = 0x0C) (lp : a.lp = 0x0B) (rp : a.rp = 0x0C) (l1 : 0x6B ≤ a.lx) (l2 : a.lx ≤ 0x7B) (rx : a.rx = a.lx - 1)
    (pl : a.plat = 0) (lo : 0x5A ≤ a.px) (hi : a.px ≤ a.lx - 0x11) : Stride.edge a = true ∧ Stride.shown a = true := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [Stride.edge, Stride.shown, HC.L, HC.R, HC.P, HC.D, Smb.Bound.SpeedLink.pos16, Bool.and_eq_true, beq_iff_eq] at *
  bv_decide

/-- As `onward_x`, whatever the running timer is. -/
theorem onward_any (x : X) (st coll area t : UInt8) (hc : coll &&& 1 = 1) (hv : x.v ≤ 0x28) : (stepX x st 1 area 0 t 5 1 coll).v < 0x80 := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  simp only [stepX, xPhysics, animSpeed, imposeFriction, tbl3, bne] at *
  bv_decide

theorem onward_face (x : X) (st coll area t : UInt8) (h : x.face = 1 ∨ x.face = 2) : (stepX x st 1 area 0 t 5 1 coll).face = 1 ∨ (stepX x st 1 area 0 t 5 1 coll).face = 2 := by
  unfold stepX
  by_cases g : st = 0 <;> simp [g, h]

theorem gentle_ok {v f d : UInt8} (h : gentle v f d = true) : Fall.vOk v f d = true := by unfold gentle at h; unfold Fall.vOk; bv_decide

/-- `hc_auto` with the lock named. -/
theorem hc_lock {r : Ram} (spring : r 0x70E = 0) (e5 : r 0x0E = 5) (dry : r 0x74E ≠ 0) (pad : r 0x6FC = 1) : hc (moveRam r) = scC (mvC (hc r) (speed r)) (r 0x723) 1 := by
  have p := (auto_pads e5 dry pad).2.2
  have k : moveRam r 0x0C = ctrl2Apply (raw (source r)) 0x0C := by
    rw [moveRam_eq]
    unfold scrollApply
    simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
    rfl
  have lock : ctrl2Apply (raw (source r)) 0x723 = r 0x723 := by
    have h := step_keep r 0x723 (by decide) (by decide) (by decide) (by decide)
    show raw (source r) 0x723 = _
    rw [← step_raw, h]
    simp (config := { decide := true }) [ctrlInApply]
  rw [← lock, ← p, k, moveRam_eq, hc_relApply, hc_scroll, hc_ctrl2Apply]
  have e : hc (raw (source r)) = mvC (hc r) (speed r) := by
    show hc (mvConc (xPhysApply (source r))) = _
    rw [hc_mvConc _ (by rw [source_70E]; exact spring), hc_xPhysApply, source_hc]
    rfl
  rw [e]

/-- His routine sets the climbing timer. -/
theorem auto_side (r : Ram) : moveRam r 0x789 = 0x18 := by
  have s : stepRam (msPreApply (ctrlInApply r)) 0x789 = 0x18 := by
    generalize msPreApply (ctrlInApply r) = q
    have e : Ram.set q 0x789 0x18 0x789 = 0x18 := Ram.set_same _ _ _
    unfold stepRam
    refine Eq.trans ?_ e
    cases q 0x1D == 0 <;> cases q 0x1D == 1 <;> simp only [Bool.cond_true, Bool.cond_false]
    · exact falling_keep _ _ (by decide)
    · exact jumpSwim_keep _ _ (by decide)
    · exact onGroundApply_keep _ _ (by decide)
    · exact onGroundApply_keep _ _ (by decide)
  rw [← s]
  unfold moveRam scrollApply
  simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
  rfl

section
attribute [local irreducible] last clearSky clearMap way loaderCells

/-- **Off the pole**: his routine as a function. -/
theorem Held.moves (h : Held l q) (g : Slack l q) (pad : q 0x6FC = 1) (st : Stepped q y) : Behind l y ∧ ∀ a ∈ sceneCells, y a = q a := by
  obtain ⟨s1, s2, s3, s4⟩ := edge_at h.screen.2
  obtain ⟨n1, n2, n3, n4, n5⟩ := edge_num l h.screen.1
  have dry : q 0x74E ≠ 0 := by
    rw [h.area]; decide
  have hi : q 0x86 ≤ (hc q).lx - 0x11 := by
    show _ ≤ q 0x71C - 0x11
    rw [s3]; exact (edge_far l h.screen.1 _ (Play.mem_allBytes _)).2 g.spot.2
  have g1 : 0x6B ≤ (hc q).lx := by show _ ≤ q 0x71C; rw [s3]; exact n1
  have g2 : (hc q).lx ≤ 0x7B := by show q 0x71C ≤ _; rw [s3]; exact n2
  have g3 : (hc q).rx = (hc q).lx - 1 := by show q 0x71D = q 0x71C - 1; rw [s3, s4]; exact n3
  obtain ⟨t1, t2⟩ := slack_shown (hc q) h.page s1 s2 g1 g2 g3 g.plat g.spot.1 hi
  have steer : Steer q := ⟨h.size, t1, t2, by unfold speedOk; have := g.pace; revert this; generalize q 0x57 = u; intro this; bv_decide,
    ⟨gentle_ok g.fall, g.state.imp_right .inr⟩⟩
  have ag := st.agree (steady st.dry steer)
  have hb := (agree_hc ag).trans (hc_lock st.dry.spring h.engine dry pad)
  -- his speed
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := auto_cells q h.engine dry pad
  have step := Smb.Bound.Opening33.read_raw (source q)
  rw [Stride.source_x, c1, c2, c3, c4, c5, c6, c7, c8] at step
  have v28 : speed q ≤ 0x28 := by
    have v80 : speed q < 0x80 := by
      have := onward_any (readX q) (q 0x1D) (q 0x490) (q 0x74E) (q 0x783) g.free g.pace
      rw [← step] at this; exact this
    have ok := speed_ok steer.speed
    revert ok v80; generalize speed q = v; unfold speedOk; intro ok v80; bv_decide
  have lk : q 0x723 ≠ 0 := by
    have : ∀ u ∈ locks, u ≠ 0 := by native_decide
    exact this _ h.lock
  have c := slack_c (hc q) (speed q) (q 0x723) v28 h.page s1 s2 g1 g2 g3 g.plat lk g.spot.1 hi
  simp only at c
  rw [← hb] at c
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := c
  have face : y 0x33 = 1 ∨ y 0x33 = 2 := by
    have e33 : y 0x33 = (readX (moveRam q)).face := ag 0x33 (by decide)
    rw [e33, x_move]
    show (readX (raw (source q))).face = 1 ∨ (readX (raw (source q))).face = 2
    rw [step]
    exact onward_face _ _ _ _ _ g.face
  -- his height
  obtain ⟨f1, f2, f3, f4⟩ := auto_sink h.engine dry pad h.one (UInt8.le_trans h.height.2 (by decide)) g.fall g.state
  have a1 := ag 0xB5 (by decide); have a2 := ag 0x9F (by decide); have a3 := ag 0x433 (by decide); have a4 := ag 0x70A (by decide)
  have a5 := ag 0x1D (by decide); have a6 := ag 0xCE (by decide)
  rw [← a1] at f1; rw [← a2, ← a3, ← a4] at f2; rw [← a5] at f3; rw [← a6, ← a2] at f4
  have height : 0x45 ≤ y 0xCE ∧ y 0xCE ≤ 0xA4 := by
    have l1 := h.height.1; have l2 := g.low; have re := g.rest; have g4 := (gentle_rest g.fall).2
    revert l1 l2 re g4 f4
    generalize q 0xCE = c; generalize q 0x9F = w; generalize y 0xCE = c'; generalize y 0x9F = w'; generalize q 0x1D = t
    intro f4 l1 l2 re g4
    by_cases E : c = 0xA0
    · have w0 := re E
      rcases f4 with ⟨_, rfl, _⟩ | rfl | rfl <;> rw [E] <;> first | decide | (rw [w0]; decide)
    · rcases f4 with ⟨_, rfl, _⟩ | rfl | rfl <;> constructor <;> bv_decide
  -- the screen stays, and so does the scroll's count
  obtain ⟨u, hu, u73, usc⟩ := move_both st.dry.spring steer.speed steer.edge
  have hu := UInt8.le_iff_toNat_le.1 hu
  simp only [UInt8.reduceToNat] at hu
  have still : (hc y).L = (hc q).L := by simp only [HC.L, d4, d5]
  have u0 : u.toNat = 0 := by
    have e1 : Scroll.screen y = Scroll.screen (moveRam q) := by unfold Scroll.screen; rw [ag 0x71A (by decide), ag 0x71C (by decide)]
    have small : (hc q).L.toNat < 0xC00 := UInt16.lt_iff_toNat_lt.1 (by
      show (hc q).L < 0xC00
      have p1 : (hc q).lp = 0x0B := s1
      revert g2 p1; generalize hc q = a; obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
      simp only [HC.L, Smb.Bound.SpeedLink.pos16]; intro g2 p1; bv_decide)
    rw [← e1, screen_left, screen_left, still, Nat.mod_eq_of_lt (by omega)] at usc
    omega
  have scene : ∀ a ∈ sceneCells, y a = q a := fun a ha => by
    by_cases n : a = 0x73D
    · rw [n, ag 0x73D (by decide), u73, show u = 0 from UInt8.toNat_inj.1 u0]; simp
    · exact st.same a (scene_moves a ha n).1 (scene_moves a ha n).2
  have low86 : ∀ u : UInt8, u.toNat + 0x11 ≤ 0x7B → u ≤ 0x6B := fun u h => UInt8.le_iff_toNat_le.2 (show _ ≤ 0x6B by omega)
  have far : (y 0x86).toNat + 0x11 ≤ l := (edge_far l h.screen.1 _ (Play.mem_allBytes _)).1 (by
    have : y 0x86 ≤ q 0x71C - 0x11 := d3
    rw [s3] at this; exact this)
  refine ⟨⟨d1, f1, (st.same _ (by decide) (by decide)).trans h.size, by rw [st.same _ (by decide) (by decide)]; exact h.lock, ⟨h.screen.1, edge_same h.screen.2 ?_⟩, ?_, face, ?_, d8, f2, height, ?_,
    ⟨.inr d2, far⟩, h.world.near scene (low86 _ (Nat.le_trans g.spot.2 n5)) (low86 _ (Nat.le_trans far n5)), fun d hd => ?_⟩, scene⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact d4
    · exact d6
    · exact d5
    · exact d7
  · rw [f3]; rcases g.state with t | t <;> rw [t] <;> decide
  · show (hc y).spd ≤ 0x28
    rcases d9 with t | t <;> rw [t]
    · exact v28
    · decide
  · rw [ag 0x789 (by decide), auto_side]; decide
  · have := sky_moves d.1 (List.mem_map.2 ⟨d, hd, rfl⟩)
    rw [st.same _ this.1 this.2]; exact h.sky d hd
end

/-! ## His routine as a joint -/

/-- A pixel in front of the collision, and where he looks. -/
def Spot (l : Nat) (x f : UInt8) : Prop := (x = 0x59 ∧ f = 1 ∨ 0x5A ≤ x) ∧ x.toNat + 0x11 ≤ l
instance (l : Nat) (x f : UInt8) : Decidable (Spot l x f) := by unfold Spot; infer_instance

theorem spots_go : ∀ q ∈ heldSpots, (q.1 ∈ heldEdges ∧ q.2 ∈ spots) ∧ Spot q.1 (heldTo q.1 q.2.1) q.2.2 ∧ Spot q.1 (heldTo q.1 (onward q.2.1)) 2 ∧ q.2.1 ≤ 0x6B ∧ (q.2.2 = 1 ∨ q.2.2 = 2) := by
  native_decide

/-- **What his routine does**, on the pole or off it. -/
structure HeldStep (x y : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges heldRanges a = false → y a = x a
  goes : ∀ l, Held l x → Behind l y

theorem edge_one {l' : Nat} (h : l ∈ heldEdges ∧ Known (heldEdge l) r) (h' : l' ∈ heldEdges ∧ Known (heldEdge l') r) : l' = l := by
  have e := (edge_at h'.2).2.2.1.symm.trans (edge_at h.2).2.2.1
  have : ∀ a ∈ heldEdges, ∀ b ∈ heldEdges, a.toUInt8 = b.toUInt8 → a = b := by native_decide
  exact this _ h'.1 _ h.1 e

theorem ranges_apart {a : UInt16} (h : inRanges heldRanges a = false) : inRanges goesRanges a = false ∧ inRanges autoRanges a = false := by
  simpa [heldRanges, inRanges, List.any_append] using h

theorem Clasp.body (h : Held l r) (g : Clasp l r) : Known clingHis r := fun d hd => by
  simp only [clingHis, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem g.state
  · exact one_mem g.rest.1
  · exact one_mem g.rest.2
  · exact one_mem h.page
  · exact one_mem h.one
  · rcases g.free with f | f <;> (dsimp only; rw [f]; decide)
  · exact one_mem h.size
  · simpa [VS.mem] using h.lock
  · exact one_mem h.area

theorem scene_goes : ∀ a, a ∈ sceneCells ∨ a ∈ skyAt → a < 0x800 ∧ inRanges goesRanges a = false := fun a ha => ⟨(pole_scene a ha).2.2.1, (pole_scene a ha).2.2.2.2.1⟩

section
attribute [local irreducible] last clearSky clearMap way loaderCells

/-- **On the pole**: behind his routine. -/
theorem Clasp.moves {p' : UInt8 × UInt8} (h : Held l x) (g : Clasp l x) (m : last.Mem x) (same : ∀ a, a < 0x800 → inRanges goesRanges a = false → y a = x a) (ce : y 0xCE = x 0xCE)
    (side : y 0x789 ≤ 0x18) (q : Known (clingPost p'.1 p'.2) y) (sp : Spot l p'.1 p'.2) (fc : p'.2 = 1 ∨ p'.2 = 2) : Behind l y := by
  have o {a : UInt16} (la : a < 0x800) (n : inRanges goesRanges a = false) := same a la n
  have w {a : UInt8 → Prop} (k : a (y 0x86)) := k
  have y86 : y 0x86 = p'.1 := one_of q (by simp [clingPost])
  have y33 : y 0x33 = p'.2 := one_of q (by simp [clingPost])
  have y9 : y 0x9F = 0 := one_of q (by simp [clingPost])
  have y4 : y 0x433 = 0 := one_of q (by simp [clingPost])
  have low86 : ∀ u : UInt8, u.toNat + 0x11 ≤ 0x7B → u ≤ 0x6B := fun u h => UInt8.le_iff_toNat_le.2 (show _ ≤ 0x6B by omega)
  have n5 := (edge_num l h.screen.1).2.2.2.2
  obtain ⟨p, hp, a86, _⟩ := g.place
  refine ⟨one_of q (by simp [clingPost]), one_of q (by simp [clingPost]), (o (by decide) (by decide)).trans h.size, by rw [o (by decide) (by decide)]; exact h.lock,
    ⟨h.screen.1, edge_same h.screen.2 fun a ha => o (by revert ha; revert a; decide) (by revert ha; revert a; decide)⟩, by rw [one_of q (a := 0x1D) (v := 3) (by simp [clingPost])]; decide,
    by rw [y33]; exact fc, by rw [one_of q (a := 0x57) (v := 0) (by simp [clingPost])]; decide, one_of q (by simp [clingPost]), ?_, by rw [ce]; exact h.height, side,
    by rw [y86, y33]; exact sp, h.world.near (fun a ha => o (scene_goes a (.inl ha)).1 (scene_goes a (.inl ha)).2) (by rw [a86]; exact (spots_go _ hp).2.2.2.1)
      (by rw [y86]; exact low86 _ (Nat.le_trans sp.2 n5)), fun d hd => ?_⟩
  · rw [y9, y4, o (a := 0x70A) (by decide) (by decide)]; exact (pulls_rest _ (glob0 m).2.2.2).1
  · have c := scene_goes d.1 (.inr (sky_in d hd))
    rw [o c.1 c.2]; exact h.sky d hd
end

section
attribute [local irreducible] last clearMap staysHeld goesHeld heightCases clingPre poleMap holdHints goesRanges staysRanges clearSky way loaderCells

theorem clasp_run {c : Plan.Core} (at_ : At 0xB0E9 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram) (auto : Known (autoCells 5 1) c.p.ram) (h : Held l c.p.ram)
    (g : Clasp l c.p.ram) : Thru last.spec V c fun c' => last.Across 0xB15A 0xF5 goesRanges c.p.ram c' ∧ Behind l c'.p.ram := by
  have b := cling_body (g.body h) m
  obtain ⟨p, hs, a5⟩ := g.place
  obtain ⟨⟨_, hp⟩, s1, s2, _, fc⟩ := spots_go _ hs
  have h1 := UInt8.le_iff_toNat_le.1 h.height.1; have h2 := UInt8.le_iff_toNat_le.1 h.height.2
  simp only [UInt8.reduceToNat] at h1 h2
  have two : ∀ p ∈ spots, p.1 ∈ ([0x59, 0x67] : List UInt8) ∧ p.2 ∈ ([1, 2] : List UInt8) := by decide
  have ys : c.p.ram 0xCE ∈ heldYs := ups_mem h1 h2
  have tick : c.p.ram 0x789 ∈ ticks := by
    have := UInt8.le_iff_toNat_le.1 h.side
    simp only [UInt8.reduceToNat] at this
    exact List.mem_map.2 ⟨(c.p.ram 0x789).toNat, List.mem_range.2 (by omega), UInt8.ofNat_toNat⟩
  have T := Area.casesAt height_table (q := (setAll (clingBody ++ [(0x33, .set [1, 2]), (0x86, .set [0x59, 0x67]), (0xCE, .set [c.p.ram 0xCE]), (0x789, .set ticks)] ++ autoCells 5 1),
    [(0xCE, .set [c.p.ram 0xCE])])) (by unfold heightCases; exact List.mem_map.2 ⟨_, ups_mem h1 h2, rfl⟩) at_ fl (fit_setAll fun d hd => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with (hd | rfl | rfl | rfl | rfl) | hd
      · exact b d hd
      · dsimp only; rw [a5.2]; simpa [VS.mem] using (two p hp).2
      · dsimp only; rw [a5.1]; simpa [VS.mem] using (two p hp).1
      · exact one_mem rfl
      · simpa [VS.mem] using tick
      · exact auto d hd) m
  by_cases t0 : c.p.ram 0x789 = 0
  · have S := Area.casesAt goes_held (q := (clingPre (heldEdge l) p heldYs [0], (0x789, .set [0x18]) :: clingPost (heldTo l (onward p.1)) 2))
      (by unfold goesHeld; exact List.mem_map.2 ⟨(l, p), hs, rfl⟩) at_ fl (cling_pre b h.screen.2 auto a5 ys (by simp [t0])) m
    refine ((S.both T List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    rintro c' ⟨⟨a, q⟩, _, q'⟩
    have q : Known ((0x789, .set [0x18]) :: clingPost (heldTo l (onward p.1)) 2) c'.p.ram := q
    exact ⟨a, g.moves (p' := (heldTo l (onward p.1), 2)) h m a.same (one_of (l := [(0xCE, .set [c.p.ram 0xCE])]) q' (by simp))
      (by rw [one_of q (a := 0x789) (v := 0x18) List.mem_cons_self]; decide) (fun d hd => q d (List.mem_cons_of_mem _ hd)) s2 (.inr rfl)⟩
  · have S := Area.casesAt stays_held (q := (clingPre (heldEdge l) p heldYs waits24, clingPost (heldTo l p.1) p.2))
      (by unfold staysHeld; exact List.mem_map.2 ⟨(l, p), hs, rfl⟩) at_ fl (cling_pre b h.screen.2 auto a5 ys (waits_mem h.side t0)) m
    refine ((S.both T List.mem_cons_self (fun _ h => h.1.here.pc) fun _ h => h.1.here.pc).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    rintro c' ⟨⟨a, q⟩, a', q'⟩
    exact ⟨a', g.moves (p' := (heldTo l p.1, p.2)) h m a'.same (one_of (l := [(0xCE, .set [c.p.ram 0xCE])]) q' (by simp))
      (by rw [a.same _ (by decide) (by unfold staysRanges goesRanges; decide)]; exact h.side) q s1 fc⟩

/-- **His routine**, `$B0E9` to `$B15A`. -/
def heldJoint : Joint last where
  cut := heldCut
  eff := HeldStep
  need r := ∃ l, Held l r
  sound := by
    rintro x c hpc hpre f ⟨l, n⟩
    have hh := f.hold
    simp only [heldCut, clingCut, Bool.and_eq_true] at hpre
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hpre
    have h1 : x.s = 0xF5 := by simpa using h1
    have at_ : At 0xB0E9 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : Known (autoCells 5 1) c.p.ram := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    have fin (c' : Plan.Core) (a : last.Across 0xB15A 0xF5 heldRanges c.p.ram c') (s : Behind l c'.p.ram) :
        (∃ y ∈ heldCut.after x, last.Fit y c') ∧ HeldStep c.p.ram c'.p.ram ∧ ∀ i ∈ saved, c'.p.ram i = c.p.ram i := by
      refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a fun d hd => ?_⟩, ⟨a.same, fun l' n' => by rw [edge_one n.screen n'.screen]; exact s⟩,
        fun i hi => a.same i (by revert i; decide) (by unfold heldRanges goesRanges; revert i; decide)⟩
      simp only [heldNew, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simpa [VS.mem, heldStates] using s.state
      · exact up_fit (a := 0x45) (b := 0xA4) s.height.1 s.height.2
      · exact one_mem s.one
    rcases n.way with g | g
    · exact (clasp_run at_ fl f.mem auto n g).mono fun c' ⟨a, s⟩ => fin c' (across_wider a fun i _ k => (ranges_apart k).1) s
    · refine ((autoJoint last last_auto).sound hpc h5 f trivial).mono fun c' ⟨⟨b, hb, fit⟩, s, sv⟩ => ?_
      have hb : b = _ := List.mem_singleton.1 hb
      subst hb
      have fh := fit.hold
      have a : last.Across 0xB15A 0xF5 heldRanges c.p.ram c' :=
        ⟨⟨fh.pc, fit.code, fh.bad, fh.i, fit.ctrl, fh.sp.trans h1⟩, mem_flags _ fh.p, fit.mem, fun i li k => s.same i li (ranges_apart k).2⟩
      refine fin c' a ?_
      obtain ⟨q, qx, stp⟩ := s.stepped
      have far : ∀ a, a ∈ heldOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt → a ≠ 0x1ED ∧ a ≠ 0x1EE := by
        have : ((heldOwn ++ (sceneCells ++ skyAt)).all fun a => a != 0x1ED && a != 0x1EE) = true := by native_decide
        intro a ha; simpa using List.all_eq_true.1 this a (by simpa using ha)
      have k {a : UInt16} (ha : a ∈ heldOwn ∨ a ∈ sceneCells ∨ a ∈ skyAt) : q a = c.p.ram a := qx a (far a ha).1 (far a ha).2
      have hq : Held l q := n.same (fun a ha => k (.inl ha)) (fun a ha => k (.inr ha)) (by rw [qx _ (by decide) (by decide)]; exact n.side)
      have gq : Slack l q := by
        rcases hq.way with w | w
        · exfalso; have t := w.state; rw [k (.inl (by decide))] at t
          rcases g.state with u | u <;> (rw [u] at t; exact absurd t (by decide))
        · exact w
      exact (hq.moves gq ((qx _ (by decide) (by decide)).trans s.right) stp).1
end

/-! ## The collision -/

/-- **What the collision does.** -/
structure HeldFeet (l : Nat) (y z : Ram) : Prop where
  same : ∀ a, a < 0x800 → inRanges poleFeetRanges a = false → z a = y a
  engine : z 0x0E = 5
  height : 0x45 ≤ z 0xCE ∧ z 0xCE ≤ 0xA0
  lands : (∃ p : UInt8 × UInt8, (l, p) ∈ heldSpots ∧ Known (stillOn p.1 p.2) z) ∨
    (0x5A ≤ y 0x86 ∧ (∀ a, a < 0x800 → inRanges footRanges a = false → z a = y a) ∧ z 0x490 &&& 1 = 1 ∧ z 0xB5 = 1 ∧
      ((z 0x1D = 2 ∧ z 0xCE = y 0xCE ∧ z 0x9F = y 0x9F ∧ z 0x433 = y 0x433 ∧ y 0xCE < 0xA0) ∨ (z 0x1D = 0 ∧ z 0xCE = 0xA0 ∧ z 0x9F = 0 ∧ z 0x433 = 0)))

theorem Behind.map (h : Behind l y) : Known clearMap y := fun d hd => by
  have hd : d ∈ way ++ clearSky := by unfold clearMap at hd; exact hd
  exact (List.mem_append.1 hd).elim (h.world.way d) (h.sky d)

/-- The pixels in front of the collision. -/
theorem reach_pixels : ∀ u ∈ allBytes, 0x5A ≤ u → u.toNat ≤ 0x6A → (∃ px ∈ looseAt, u ∈ px) ∨ u ∈ ups 0x66 0x69 := by native_decide
theorem far_spots : ∀ l ∈ heldEdges, (l, ((0x59, 1) : UInt8 × UInt8)) ∈ heldSpots ∧ (0x77 ≤ l → (l, ((0x67, 2) : UInt8 × UInt8)) ∈ heldSpots) := by native_decide
theorem grip_low : ∀ u ∈ ups 0x66 0x69, 0x66 ≤ u.toNat := by native_decide

section
attribute [local irreducible] last clearMap heldPre poleFeetHints ups clearSky way loaderCells

theorem held_pre {a : Nat} {px fs ys : List UInt8} (h : Behind l r) (m : last.Mem r) (auto : Known (autoCells 5 1) r) (ha : a ≤ l) (h1 : r 0x86 ∈ px) (h2 : r 0x33 ∈ fs) (h3 : r 0xCE ∈ ys) :
    ∀ d ∈ heldPre a px fs ys (r 0x1D), d.2.mem (r d.1) = true := by
  obtain ⟨g1, g2, g3, -⟩ := glob0 m
  obtain ⟨z1, z2, z3⟩ := last_size m
  obtain ⟨n1, n2, _, n4, n5⟩ := edge_num l h.screen.1
  have ln : (r 0x71C).toNat = l := by
    rw [(edge_at h.screen.2).2.2.1]; exact (by native_decide : ∀ l ∈ heldEdges, l.toUInt8.toNat = l) l h.screen.1
  unfold heldPre
  refine fit_setAll fun d hd => ?_
  rcases List.mem_append.1 hd with hd | hd
  · rcases List.mem_append.1 hd with hd | hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem rfl
      · simpa [VS.mem] using h2
      · exact one_mem h.page
      · simpa [VS.mem] using h1
      · exact ups_fit (Nat.zero_le _) (UInt8.le_iff_toNat_le.1 h.pace)
      · simpa [VS.mem] using h3
      · exact one_mem h.one
      · exact ups_fit (Nat.zero_le _) (UInt8.le_iff_toNat_le.1 (gentle_rest h.fall).2)
      · exact one_mem z3
      · exact z1
      · exact z2
      · exact one_mem g1
      · exact one_mem g2
      · exact one_mem g3
      · exact ups_fit (by rw [ln]; exact ha) (by rw [ln]; exact n5)
    · exact h.map d hd
  · exact auto d hd

theorem held_feet_run {c : Plan.Core} (at_ : At 0xB15A 0xF5 c) (fl : c.p.regs.p &&& 0x3C = 0x24) (m : last.Mem c.p.ram) (auto : Known (autoCells 5 1) c.p.ram) (h : Behind l c.p.ram) :
    Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 poleFeetRanges c.p.ram c' ∧ HeldFeet l c.p.ram c'.p.ram := by
  have w1 : (poleAirRanges.all poleFeetRanges.contains) = true := by native_decide
  have w2 : (stayRanges.all poleFeetRanges.contains) = true := by native_decide
  have w3 : (footRanges.all poleFeetRanges.contains) = true := by native_decide
  have w4 : (stayRanges.all footRanges.contains) = true := by native_decide
  have low := UInt8.le_iff_toNat_le.1 h.height.2
  simp only [UInt8.reduceToNat] at low
  have two : c.p.ram 0x33 ∈ ([1, 2] : List UInt8) := by rcases h.face with f | f <;> rw [f] <;> decide
  have l6 := (edge_num l h.screen.1).2.2.2.1
  -- out of the pole's reach
  have free {px : List UInt8} (hpx : px ∈ looseAt) (h1 : c.p.ram 0x86 ∈ px) (h5 : 0x5A ≤ c.p.ram 0x86) :
      Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 poleFeetRanges c.p.ram c' ∧ HeldFeet l c.p.ram c'.p.ram := by
    by_cases a : c.p.ram 0xCE < 0xA0
    · obtain ⟨ys, hy, y⟩ := lower_of h.height.1 a
      refine (Area.cases held_air_free (q := (heldPre 0x6B px [1, 2] ys (c.p.ram 0x1D), openAir))
        (List.mem_flatMap.2 ⟨px, hpx, List.mem_flatMap.2 ⟨_, h.state, List.mem_map.2 ⟨ys, hy, rfl⟩⟩⟩) at_ fl (held_pre h m auto l6 h1 two y) m).mono fun c' ⟨x, q⟩ => ?_
      have q : Known openAir c'.p.ram := q
      have x' := across_wider x fun i _ n => ranges_sub w2 n
      have e := x.same 0xCE (by decide) (by decide)
      exact ⟨x', x'.same, one_of q (by simp [openAir]), by rw [e]; exact ⟨h.height.1, UInt8.le_of_lt a⟩, .inr ⟨h5, fun i li n => x.same i li (ranges_sub w4 n),
        odd_of (q (0x490, odds) (by simp [openAir])), (x.same _ (by decide) (by decide)).trans h.one,
        .inl ⟨one_of q (by simp [openAir]), e, x.same _ (by decide) (by decide), x.same _ (by decide) (by decide), a⟩⟩⟩
    · have a' := UInt8.le_iff_toNat_le.1 (UInt8.not_lt.1 a)
      simp only [UInt8.reduceToNat] at a'
      refine (Area.cases held_block_free (q := (heldPre 0x6B px [1, 2] (ups 0xA0 0xA4) (c.p.ram 0x1D), stoodAt 0xA0))
        (List.mem_flatMap.2 ⟨px, hpx, List.mem_map.2 ⟨_, h.state, rfl⟩⟩) at_ fl (held_pre h m auto l6 h1 two (ups_mem a' low)) m).mono fun c' ⟨x, q⟩ => ?_
      have q : Known (stoodAt 0xA0) c'.p.ram := q
      have x' := across_wider x fun i _ n => ranges_sub w3 n
      have e : c'.p.ram 0xCE = 0xA0 := one_of q (by simp [stoodAt])
      exact ⟨x', x'.same, one_of q (by simp [stoodAt]), by rw [e]; decide, .inr ⟨h5, x.same, odd_of (q (0x490, odds) (by simp [stoodAt])), one_of q (by simp [stoodAt]),
        .inr ⟨one_of q (by simp [stoodAt]), e, one_of q (by simp [stoodAt]), one_of q (by simp [stoodAt])⟩⟩⟩
  -- in its reach
  have grip {g : Nat × List UInt8} {p : UInt8 × UInt8} (hg : g ∈ gripAt) (hp : p ∈ spots) (gl : g.1 ≤ l) (h1 : c.p.ram 0x86 ∈ g.2) (h2 : c.p.ram 0x33 = p.2) (hs : (l, p) ∈ heldSpots) :
      Thru last.spec V c fun c' => last.Across 0xB15D 0xF5 poleFeetRanges c.p.ram c' ∧ HeldFeet l c.p.ram c'.p.ram := by
    by_cases a : c.p.ram 0xCE < 0xA0
    · obtain ⟨ys, hy, y⟩ := lower_of h.height.1 a
      refine (Area.cases held_air_grip (q := (heldPre g.1 g.2 [p.2] ys (c.p.ram 0x1D), stillOn p.1 p.2))
        (List.mem_flatMap.2 ⟨g, hg, List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨_, h.state, List.mem_map.2 ⟨ys, hy, rfl⟩⟩⟩⟩) at_ fl
        (held_pre h m auto gl h1 (by rw [h2]; exact List.mem_singleton.2 rfl) y) m).mono fun c' ⟨x, q⟩ => ?_
      have q : Known (stillOn p.1 p.2) c'.p.ram := q
      have x' := across_wider x fun i _ n => ranges_sub w1 n
      exact ⟨x', x'.same, one_of q (by simp [stillOn]), by rw [x.same 0xCE (by decide) (by decide)]; exact ⟨h.height.1, UInt8.le_of_lt a⟩, .inl ⟨p, hs, q⟩⟩
    · have a' := UInt8.le_iff_toNat_le.1 (UInt8.not_lt.1 a)
      simp only [UInt8.reduceToNat] at a'
      refine (Area.cases held_block_grip (q := (heldPre g.1 g.2 [p.2] (ups 0xA0 0xA4) (c.p.ram 0x1D), (0xCE, .set [0xA0]) :: stillOn p.1 p.2))
        (List.mem_flatMap.2 ⟨g, hg, List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨_, h.state, rfl⟩⟩⟩) at_ fl
        (held_pre h m auto gl h1 (by rw [h2]; exact List.mem_singleton.2 rfl) (ups_mem a' low)) m).mono fun c' ⟨x, q⟩ => ?_
      have q : Known ((0xCE, .set [0xA0]) :: stillOn p.1 p.2) c'.p.ram := q
      exact ⟨x, x.same, one_of q (by simp [stillOn]), by rw [one_of q (a := 0xCE) (v := 0xA0) List.mem_cons_self]; decide,
        .inl ⟨p, hs, fun d hd => q d (List.mem_cons_of_mem _ hd)⟩⟩
  obtain ⟨f1, f2⟩ := far_spots l h.screen.1
  rcases h.spot.1 with ⟨a, b⟩ | a
  · exact grip (g := (0x6B, [0x59])) (p := (0x59, 1)) (by simp [gripAt]) (by decide) l6 (List.mem_singleton.2 a) b f1
  · have n := UInt8.le_iff_toNat_le.1 h.near.2
    rcases reach_pixels _ (Play.mem_allBytes _) a n with ⟨px, hpx, u⟩ | u
    · exact free hpx u a
    · have l7 : 0x77 ≤ l := by have := grip_low _ u; have := h.spot.2; omega
      rcases h.face with f | f
      · exact grip (g := (0x77, ups 0x66 0x69)) (p := (0x59, 1)) (by simp [gripAt]) (by decide) l7 u f f1
      · exact grip (g := (0x77, ups 0x66 0x69)) (p := (0x67, 2)) (by simp [gripAt]) (by decide) l7 u f (f2 l7)

/-- **The collision**, `$B15A` to `$B15D`. -/
def heldFeetJoint : Joint last where
  cut := poleFeetCut
  eff y z := ∀ l, Behind l y → HeldFeet l y z
  need r := ∃ l, Behind l r
  sound := by
    rintro x c hpc hpre f ⟨l, n⟩
    have hh := f.hold
    simp only [poleFeetCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpre
    have at_ : At 0xB15A 0xF5 c := ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
    have fl := mem_flags _ (VS.sub_sound h2 hh.p)
    have auto : Known (autoCells 5 1) c.p.ram := fun d hd => VS.sub_sound (List.all_eq_true.1 h4 d hd) (known_mem hh d.1)
    refine (held_feet_run at_ fl f.mem auto n).mono fun c' ⟨a, s⟩ => ?_
    refine ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 a ?_⟩, fun l' n' => by rw [edge_one n.screen n'.screen]; exact s,
      fun i hi => a.same i (by revert i; decide) (by revert i; decide)⟩
    have key : (c'.p.ram 0x1D ∈ ([0, 2, 3] : List UInt8)) ∧ c'.p.ram 0xB5 = 1 ∧ c'.p.ram 0x490 &&& 1 = 1 := by
      rcases s.lands with ⟨p, _, q⟩ | ⟨_, _, o, b, ⟨t, _⟩ | ⟨t, _⟩⟩
      · refine ⟨by rw [one_of q (a := 0x1D) (v := 3) (by simp [stillOn])]; decide, one_of q (by simp [stillOn]), ?_⟩
        rw [one_of q (a := 0x490) (v := 0xFF) (by simp [stillOn])]; decide
      · exact ⟨by rw [t]; decide, b, o⟩
      · exact ⟨by rw [t]; decide, b, o⟩
    obtain ⟨k1, k3, k4⟩ := key
    intro d hd
    simp only [poleFeetNew, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_mem s.engine
    · simpa [VS.mem] using k1
    · exact up_fit (a := 0x45) (b := 0xA0) s.height.1 s.height.2
    · exact one_mem k3
    · exact all_odds k4
end

#print axioms heldJoint
#print axioms heldFeetJoint
end Smb.Level.Surface.Home
