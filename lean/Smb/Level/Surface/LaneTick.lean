import Smb.Level.Surface.LaneHead
import Smb.Level.Surface.LaneHalf
import Smb.Level.Surface.CommonBase
import Smb.Level.Surface.FreshStep

/-!
# Both goombas of 1-1 stay in their row, and how low a stomp is

`Rowed r`: each of the slots 0 and 1 holds a goomba in the row `$B8`, walking or flat, on the page of the screen; or a defeated one, or nothing, or the star flag. `Tracked r`: besides, their boxes are
the small one, and his speed is one of `gaits` and his height with his box one of `spots` (`Caught`).

* `lane_tick`: a tick keeps `Rowed`, from normal control or while he is hurt, wherever he is in front of the pole, whatever he does to them and they to him, and whatever he is doing behind it; and
  `Tracked`, if he is in control or hurt behind it. In a frame in which he is frozen, a stomp from a fall is at `$CE` = `$A6` or lower down, on the screen.
  Asked for: the map (`Opened`), where his height is behind his routine (`Readied`), that a goomba in its row is over the columns 160 to 187 with floor under it (`Close`), and that there
  is no power-up.
* `laned_kept`: `Tracked` as a class of `Common.Kept` (`Laned`), up to charge 1416: until then no goomba can be right of column 187 (`Herd`), and it has floor there (`near_of`). Nothing is asked for.
* `Laned.tall`, `Laned.low`: the fields `tall` and `low` of `Common.Remains`, up to charge 1415: `$9F` = `$FC` is the speed of a stomp for at most 7 frames, in which he climbs 24 pixels.
-/
namespace Smb.Level.Surface.Lanes
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Stride
open Smb.Bound.SpeedLink (HC hc)

variable {r r' : Ram} {c c' : Plan.Core} {n q : Nat}

/-- **Both goombas are in their row**, defeated, or gone. -/
abbrev Rowed (r : Ram) : Prop := Both r

/-- A goomba in its row is over the columns 160 to 187, and has floor there. -/
def Near (r : Ram) : Prop := Close 0 r ∧ Close 1 r

theorem held_lane : ([0, 1] : List Foe).all (fun k => (laneCells k ++ [k.page, k.pixel]).all heldH.contains) = true := by native_decide
theorem Rowed.held (h : Rowed r) (e : ∀ a ∈ heldH, r' a = r a) : Rowed r' := by
  have m {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) : ∀ a ∈ laneCells k, r' a = r a := fun a ha => e a (by
    simpa using List.all_eq_true.1 (List.all_eq_true.1 held_lane k hk) a (List.mem_append_left _ ha))
  exact ⟨h.1.same (m (by decide)), h.2.same (m (by decide))⟩

theorem row_cells {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) : ∀ d ∈ rowOn k rowHeight, d.1 ∈ heldH := fun d hd =>
  mem_ofs (l := fun k => (rowOn k rowHeight).map (·.1)) (m := fun _ => heldH) (by native_decide) hk (List.mem_map_of_mem hd)

/-- The boxes of both goombas are the small one. In front of the enemies' turns `Caught` holds. -/
structure Tracked (r : Ram) : Prop where
  rowed : Rowed r
  sized : Sized r
  near : Within 0 r ∧ Within 1 r
  caught : Caught r

theorem paused_cells : (([0, 1] : List Foe).all fun k => (laneCells k ++ withinCells k).all pausedCells.contains) = true ∧ (sizes ++ [0xB5, 0xCE, 0x9F, 0x433, 0x709, 0x70A, 0x4AD, 0x4AF, 0x3D0]).all pausedCells.contains = true := by native_decide
theorem spot_cells : spots.all (fun l => l.all fun d => ([0xB5, 0xCE, 0x9F, 0x4AD, 0x4AF, 0x3D0] : List UInt16).contains d.1) = true := by native_decide
theorem Spot.same (h : Spot r) (e : ∀ a ∈ ([0xB5, 0xCE, 0x9F, 0x4AD, 0x4AF, 0x3D0] : List UInt16), r' a = r a) : Spot r' := by
  obtain ⟨l, hl, k⟩ := h
  exact ⟨l, hl, k.same fun d hd => e _ (by simpa using List.all_eq_true.1 (List.all_eq_true.1 spot_cells l hl) d hd)⟩
theorem Caught.same (h : Caught r) (e : ∀ a ∈ ([0xB5, 0xCE, 0x9F, 0x433, 0x709, 0x70A, 0x4AD, 0x4AF, 0x3D0] : List UInt16), r' a = r a) : Caught r' :=
  ⟨h.pace.same fun a ha => e a ((by decide : ∀ a ∈ ([0xB5, 0xCE, 0x9F, 0x433, 0x709, 0x70A] : List UInt16), a ∈ ([0xB5, 0xCE, 0x9F, 0x433, 0x709, 0x70A, 0x4AD, 0x4AF, 0x3D0] : List UInt16)) a ha),
    h.spot.same fun a ha => e a ((by decide : ∀ a ∈ ([0xB5, 0xCE, 0x9F, 0x4AD, 0x4AF, 0x3D0] : List UInt16), a ∈ ([0xB5, 0xCE, 0x9F, 0x433, 0x709, 0x70A, 0x4AD, 0x4AF, 0x3D0] : List UInt16)) a ha)⟩
theorem Tracked.paused (h : Tracked r) (e : ∀ a ∈ pausedCells, r' a = r a) : Tracked r' := by
  have m {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) : ∀ a ∈ laneCells k, r' a = r a := fun a ha => e a (by simpa using List.all_eq_true.1 (List.all_eq_true.1 paused_cells.1 k hk) a (List.mem_append_left _ ha))
  have n {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) : ∀ a ∈ withinCells k, r' a = r a := fun a ha => e a (by simpa using List.all_eq_true.1 (List.all_eq_true.1 paused_cells.1 k hk) a (List.mem_append_right _ ha))
  have o {a : UInt16} (ha : a ∈ sizes ++ [0xB5, 0xCE, 0x9F, 0x433, 0x709, 0x70A, 0x4AD, 0x4AF, 0x3D0]) : r' a = r a := e a (by simpa using List.all_eq_true.1 paused_cells.2 a ha)
  exact ⟨⟨h.rowed.1.same (m (by decide)), h.rowed.2.same (m (by decide))⟩, h.sized.same fun a ha => o (List.mem_append_left _ ha), ⟨h.near.1.keep (n (by decide)), h.near.2.keep (n (by decide))⟩, h.caught.same fun a ha => o (List.mem_append_right _ ha)⟩

/-! ## The second half, for him -/

theorem quiet_of {l : Cells} {v : VS} (hl : l ∈ unseenV :: farC) (hv : v ∈ [downV, riseV]) : (0x9F, v) :: l ∈ quiets :=
  List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨l, hl, List.mem_map.2 ⟨v, hv, rfl⟩⟩)

/-- **The case that is told apart**: his speed is `$FC` already, or no stomp is possible, or he is low (`nearC`, `landC`). -/
theorem case_of (h : Caught r) : r 0x9F = 0xFC ∨ (∃ l ∈ unseenV :: farC, ∃ v ∈ [downV, riseV], Has ((0x9F, v) :: l) r ∧ v.mem 0xFC = false) ∨ Has nearC r ∨ Has landC r := by
  by_cases e : r 0x9F = 0xFC
  · exact .inl e
  have speed {l : Cells} (hl : l ∈ unseenV :: farC) (k : Has l r) : ∃ l ∈ unseenV :: farC, ∃ v ∈ [downV, riseV], Has ((0x9F, v) :: l) r ∧ v.mem 0xFC = false := by
    by_cases d : r 0x9F < 0x80
    · exact ⟨l, hl, downV, by simp, has_cons (mem_bytes.2 (by simpa using d)) k, by native_decide⟩
    · exact ⟨l, hl, riseV, by simp, has_cons (mem_bytes.2 (by simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]; exact ⟨UInt8.not_lt.1 d, e⟩)) k, by native_decide⟩
  obtain ⟨l, hl, k⟩ := h.spot
  rcases List.mem_append.1 hl with hl | hl
  · exact .inr (.inl (speed (List.mem_cons_of_mem _ hl) k))
  rcases List.mem_cons.1 hl with rfl | hl
  · exact .inr (.inr (.inl k))
  rcases List.mem_cons.1 hl with rfl | hl
  · exact .inr (.inr (.inr k))
  · obtain ⟨u, _, rfl⟩ := List.mem_map.1 hl
    exact .inr (.inl (speed List.mem_cons_self k.right))
theorem land_iff : Has landC r ↔ r 0xB5 = 1 ∧ 0xA0 ≤ (r 0xCE).toNat ∧ (r 0x9F = 0 ∨ 0x80 ≤ r 0x9F) := by
  constructor
  · intro k
    exact ⟨by simpa [VS.mem] using k (0xB5, .set [1]) (by simp [landC]), by simpa [UInt8.le_iff_toNat_le] using mem_bytes.1 (k (0xCE, bytes (0xA0 ≤ ·)) (by simp [landC])),
      by simpa using mem_bytes.1 (k (0x9F, bytes fun u => u = 0 || 0x80 ≤ u) (by simp [landC]))⟩
  · rintro ⟨a, b, d⟩
    exact has_cons (by simp [VS.mem, a]) (has_cons (mem_bytes.2 (by simpa [UInt8.le_iff_toNat_le] using b)) (has_cons (mem_bytes.2 (by simpa using d)) has_nil))
theorem Goes.moves (D : Goes r) (S : Stays r) : False := by
  obtain ⟨e, d, hd, k⟩ := S
  cases D with
  | ctrl f => rw [f] at e; exact absurd e (by decide)
  | hurt H =>
    have a := within_iff.1 H.2; have b := within_iff.1 k
    simp only [stills, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · have x : (0xF1 : UInt8).toNat ≤ (r 0x747).toNat := b.1
      have y : (r 0x747).toNat ≤ (0xF0 : UInt8).toNat := a.2
      exact absurd (Nat.le_trans x y) (by decide)
    · have x : (r 0x747).toNat ≤ (0xC9 : UInt8).toNat := b.2
      have y : (0xCA : UInt8).toNat ≤ (r 0x747).toNat := a.1
      exact absurd (Nat.le_trans y x) (by decide)

theorem done_not (h : r 0x0E = 8 ∨ r 0x0E = 0xA) : ¬ Has doneC r := fun k => by
  have := k (0x0E, .set [5, 0xB]) (List.mem_singleton.2 rfl)
  rcases h with h | h <;> simp [VS.mem, h] at this

/-- `$9F` = `$FC`, and he has not just got it from there. -/
theorem quiet_held {l : Cells} {v : VS} (hv : v.mem 0xFC = false) (H : Halved ((0x9F, v) :: l) r r') (e : r' 0x0E = 8 ∨ r' 0x0E = 0xA) : r' 0x9F = r 0x9F := by
  rcases H.hold.fall with f | f
  · exact f
  · have k := H.hold.kind.resolve_right (done_not e) (0x9F, v) (by simp [later])
    rw [f, hv] at k; exact absurd k (by decide)

/-- **Behind the enemies' turns** `Caught` holds again, if he is in control or hurt. -/
theorem caught_on (h : Caught r) (hs : ∀ a ∈ hisS, r' a = r a) (f : r' 0x9F = r 0x9F ∨ r' 0x9F = 0xFC ∧ r 0xB5 = 1 ∧ 0xA0 ≤ (r 0xCE).toNat) (b : (∃ u ∈ skies, Has u r) → Has unseenV r') : Caught r' := by
  have e1 := hs 0xB5 (by decide); have e2 := hs 0xCE (by decide); have e4 := hs 0x433 (by decide); have e5 := hs 0x709 (by decide); have e6 := hs 0x70A (by decide)
  have e7 := hs 0x4AD (by decide); have e8 := hs 0x4AF (by decide)
  constructor
  · rcases f with f | ⟨f, b1, low⟩
    · exact h.pace.same fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · have go (g : r 0x709 = 0x28 ∧ r 0x70A = 0x28) : Pace r' := by
        have n := (r 0x433).toNat_lt
        exact .climb (by rw [e5, e6]; exact g) ((r 0x433).toNat / 40) (by omega) f (by rw [e4]; omega) (by rw [e1]; exact b1) (by rw [e2]; omega)
      cases h.pace with
      | lept g => exact .lept (by rwa [e6])
      | new _ _ _ g => exact absurd low (by omega)
      | fall g => exact go g
      | fast g => exact go g
      | slow g => exact go g
      | climb g => exact go g
  · obtain ⟨l, hl, k⟩ := h.spot
    rcases List.mem_append.1 hl with hl | hl
    · exact far_spot hl (far_same hl k e7 e8)
    rcases List.mem_cons.1 hl with rfl | hl
    · obtain ⟨p, q⟩ := near_iff.1 k; exact near_spot (near_iff.2 ⟨by rw [e1]; exact p, by rw [e2]; exact q⟩)
    rcases List.mem_cons.1 hl with rfl | hl
    · refine land_spot (has_cons (by rw [e1]; exact k (0xB5, .set [1]) (by simp [landC])) (has_cons (by rw [e2]; exact k (0xCE, bytes (0xA0 ≤ ·)) (by simp [landC])) (has_cons (mem_bytes.2 ?_) has_nil)))
      rcases f with f | ⟨f, _⟩
      · rw [f]; exact mem_bytes.1 (k (0x9F, bytes fun u => u = 0 || 0x80 ≤ u) (by simp [landC]))
      · rw [f]; decide
    · have up {u : Cells} (hu : u ++ unseenV ∈ upC) (hc : ∀ d ∈ u, d.1 = 0xB5 ∨ d.1 = 0xCE) (k : Has (u ++ unseenV) r) (s : ∃ u ∈ skies, Has u r) : Spot r' :=
        up_spot hu ((k.left.same fun d hd => by rcases hc d hd with e | e <;> rw [e] <;> assumption).app (b s))
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
      have hu' := hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      have hm : u ++ unseenV ∈ upC := List.mem_map.2 ⟨u, hu', rfl⟩
      rcases hu with rfl | rfl | rfl
      · exact up hm (by simp) k ⟨_, by simp [skies], k.left⟩
      · exact up hm (by simp) k ⟨_, by simp [skies], k.left⟩
      · refine up hm (by simp) k ?_
        have bF := k.left (0xB5, .set [0xFF]) (by simp)
        by_cases z : r 0xCE = 0
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), has_cons bF (has_cons (by simp [VS.mem, z]) has_nil)⟩
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), has_cons bF (has_cons (mem_bytes.2 ?_) has_nil)⟩
          have : (r 0xCE).toNat ≠ 0 := fun h => z (nat_byte h)
          simpa using UInt8.le_iff_toNat_le.2 (show (1 : UInt8).toNat ≤ _ by simp; omega)

/-- **The body of the handler.** `Q` is anything that every case of the second half gives. -/
theorem lane_body (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (two : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (mm : late.Mem c.p.ram) (F : Fine c.p.ram)
    (B : Tracked c.p.ram) (N : Near c.p.ram) (o : Others c.p.ram) (nu : c.p.ram 0x1B ≠ 0x2E) :
    Thru late.spec [] c (late.Ran (fun r r' => Rowed r' ∧ Sized r' ∧ (Within 0 r' ∧ Within 1 r') ∧ (r' 0x0E = 8 ∨ r' 0x0E = 0xA → Caught r') ∧
      (Stays r → r 0x9F < 0x80 → r 0x791 = 0 → r' 0x0E = 8 → r' 0x9F = 0xFC → 0xA6 ≤ (r' 0xCE).toNat ∧ r' 0xB5 = 1)) c.p.ram) := by
  have pre : Thru late.spec [] c fun d => Paused c.p.ram d ∨ (Reached c.p.ram d ∧ Caught d.p.ram ∧ (Stays c.p.ram → ∀ a ∈ frozen, d.p.ram a = c.p.ram a)) := by
    rcases F.doing with D | S
    · exact (reach h hf two mm F D B.caught.pace).mono fun d T => T.imp id fun ⟨R, C⟩ => ⟨R, C, fun S => (Goes.moves D S).elim⟩
    · refine (still_reach h hf two mm (opened_soled F.opened) S).mono fun d T => T.imp id fun ⟨R, e⟩ => ⟨R, B.caught.same fun a ha => e a ((by decide :
        ∀ a ∈ ([0xB5, 0xCE, 0x9F, 0x433, 0x709, 0x70A, 0x4AD, 0x4AF, 0x3D0] : List UInt16), a ∈ frozen) a ha), fun _ => e⟩
  refine pre.bind fun d T => ?_
  rcases T with P | ⟨R, C, st⟩
  · have T := B.paused P.rel
    exact Thru.here P.here.bad (P.mem.quiet late_limits) ⟨P.here, P.flags, P.mem, P.two, P.same, T.rowed, T.sized, T.near, fun _ => T.caught, fun _ lo _ _ f => by
      rw [P.rel 0x9F (by decide)] at f; rw [f] at lo; exact absurd lo (by decide)⟩
  have k {l : List UInt16} (hl : (l.all fun a => heldH.contains a) = true) : ∀ a ∈ l, d.p.ram a = c.p.ram a := fun a ha => R.held a (mem_of hl ha)
  have B1 := B.rowed.held R.held
  have o1 : Others d.p.ram := o.same (k (by native_decide))
  have close {k' : Foe} (hk : k' ∈ ([0, 1] : List Foe)) (N : Close k' c.p.ram) : Close k' d.p.ram := N.same (fun g => g.same fun d hd => (R.held _ (row_cells hk d hd)).symm)
    (k (l := [Foe.page 0, Foe.pixel 0, Foe.page 1, Foe.pixel 1]) (by native_decide) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> simp))
    (k (l := [Foe.page 0, Foe.pixel 0, Foe.page 1, Foe.pixel 1]) (by native_decide) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> simp)) (k (by native_decide))
  have half {h : Cells} (hq : h ∈ [] :: quiets) (G : Has h d.p.ram) := half_lanes R.here (R.body.app fun x hx => by rw [List.mem_singleton.1 hx]; exact R.mode) B1.1 B1.2 o1 R.soled (close (by decide) N.1) (close (by decide) N.2)
    (B.sized.same (k (by native_decide))) (by rw [k (l := [0x1B]) (by native_decide) _ (by simp)]; exact nu) hq G
  have fin {h : Cells} {z : Plan.Core} (Z : late.Ran (Halved h) d.p.ram z)
      (sp : z.p.ram 0x0E = 8 ∨ z.p.ram 0x0E = 0xA → z.p.ram 0x9F = d.p.ram 0x9F ∨ z.p.ram 0x9F = 0xFC ∧ d.p.ram 0xB5 = 1 ∧ 0xA0 ≤ (d.p.ram 0xCE).toNat)
      (lw : Stays c.p.ram → c.p.ram 0x9F < 0x80 → c.p.ram 0x791 = 0 → z.p.ram 0x0E = 8 → z.p.ram 0x9F = 0xFC → 0xA6 ≤ (d.p.ram 0xCE).toNat ∧ d.p.ram 0xB5 = 1) :
      late.Ran (fun r r' => Rowed r' ∧ Sized r' ∧ (Within 0 r' ∧ Within 1 r') ∧ (r' 0x0E = 8 ∨ r' 0x0E = 0xA → Caught r') ∧
        (Stays r → r 0x9F < 0x80 → r 0x791 = 0 → r' 0x0E = 8 → r' 0x9F = 0xFC → 0xA6 ≤ (r' 0xCE).toNat ∧ r' 0xB5 = 1)) c.p.ram z :=
    ⟨Z.here, Z.flags, Z.mem, Z.two, fun i hi => (Z.same i hi).trans (R.saved i hi), Z.rel.both, Z.rel.sized, Z.rel.near, fun e => caught_on C Z.rel.hold.same (sp e) Z.rel.bits, fun s a b e f => by
      rw [Z.rel.hold.same 0xCE (by decide), Z.rel.hold.same 0xB5 (by decide)]; exact lw s a b e f⟩
  have s9 (s : Stays c.p.ram) : d.p.ram 0x9F = c.p.ram 0x9F := st s _ (by decide)
  rcases case_of C with e | ⟨l, hl, v, hv, G, nv⟩ | e
  · exact (Thru.drop (half (h := []) List.mem_cons_self has_nil)).mono fun z Z => fin Z (fun _ => .inl (Z.rel.hold.fall.elim id fun f => f.trans e.symm)) fun s lo _ _ _ => by
      rw [← s9 s, e] at lo; exact absurd lo (by decide)
  · exact (Thru.drop (half (List.mem_cons_of_mem _ (quiet_of hl hv)) G)).mono fun z Z => fin Z (fun e => .inl (quiet_held nv Z.rel e)) fun s lo _ e8 f => by
      rw [quiet_held nv Z.rel (.inl e8), s9 s] at f; rw [f] at lo; exact absurd lo (by decide)
  have e' : d.p.ram 0xB5 = 1 ∧ 0xA0 ≤ (d.p.ram 0xCE).toNat := e.elim (fun k => by have := near_iff.1 k; exact ⟨this.1, by omega⟩) fun k => by have := land_iff.1 k; exact ⟨this.1, this.2.1⟩
  by_cases z0 : d.p.ram 0x791 = 0 ∧ d.p.ram 0x9F = 0
  · refine (Thru.drop (half (h := restingC) (List.mem_cons_of_mem _ List.mem_cons_self) (has_cons (by simp [VS.mem, z0.2]) (has_cons (by simp [VS.mem, z0.1]) has_nil)))).mono fun z Z => fin Z
      (fun _ => Z.rel.hold.fall.imp id fun f => ⟨f, e'⟩) fun _ _ _ e8 f => ?_
    have w := Z.rel.hold.kind.resolve_right (done_not (.inl e8)) (0x9F, .set [0, 0xFD, 0xFE, 0xFF]) (by simp [later, restingC])
    rw [f] at w; exact absurd w (by decide)
  · refine (Thru.drop (half (h := []) List.mem_cons_self has_nil)).mono fun z Z => fin Z (fun _ => Z.rel.hold.fall.imp id fun f => ⟨f, e'⟩) fun s lo b _ _ => ?_
    rw [← s9 s] at lo
    have b' : d.p.ram 0x791 = 0 := (st s 0x791 (by decide)).trans b
    rcases e with k | k
    · have := near_iff.1 k; exact ⟨this.2, this.1⟩
    · exact (land_iff.1 k).2.2.elim (fun v => absurd ⟨b', v⟩ z0) fun v => absurd lo (UInt8.not_lt.2 v)

/-- **A tick.** -/
theorem lane_tick (E : Entry late.Between c) (F : Fine c.p.ram) (B : Tracked c.p.ram) (N : Near c.p.ram) (o : Others c.p.ram) (nu : c.p.ram 0x1B ≠ 0x2E) (t : Tick oneOne c 1 c') :
    Rowed c'.p.ram ∧ Sized c'.p.ram ∧ (Within 0 c'.p.ram ∧ Within 1 c'.p.ram) ∧ (c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA → Caught c'.p.ram) ∧
      (Stays c.p.ram → c.p.ram 0x9F < 0x80 → c.p.ram 0x791 = 0 → c'.p.ram 0x0E = 8 → c'.p.ram 0x9F = 0xFC → 0xA6 ≤ (c'.p.ram 0xCE).toNat ∧ c'.p.ram 0xB5 = 1) :=
  ((Steer.late_tick (R := fun r r' => Rowed r' ∧ Sized r' ∧ (Within 0 r' ∧ Within 1 r') ∧ (r' 0x0E = 8 ∨ r' 0x0E = 0xA → Caught r') ∧
      (Stays r → r 0x9F < 0x80 → r 0x791 = 0 → r' 0x0E = 8 → r' 0x9F = 0xFC → 0xA6 ≤ (r' 0xCE).toNat ∧ r' 0xB5 = 1)) E fun d h' hf e => by
    have two := E.ram.two
    have m := E.ram.mem
    rw [← e] at two m F B N o nu
    exact lane_body h' hf two m F B N o nu).2 1 c' t).2.ram.2

/-! ## At the exit pipe, and as a class -/

open Smb.Bound.Sweep (eqByte) in
private theorem arrival_rows : ([(0x0F, 1), (0x16, 6), (0x1E, 0), (0x58, 0xF8), (0xCF, 0xB8), (0xB6, 1), (0x10, 1), (0x17, 6), (0x1F, 0), (0x59, 0xF8), (0xD0, 0xB8), (0xB7, 1)] :
    List (UInt16 × UInt8)).all (fun d => eqByte Smb.Bound.Sweep.Rise.arrival.g d.1 d.2) = true := by native_decide

open Smb.Bound.Sweep (eqByte) in
private theorem arrival_his : ([(0x49A, 9), (0x49B, 9), (0x70A, 0x28), (0x709, 0), (0x9F, 0), (0xB5, 1), (0xCE, 0x90), (0x4AD, 0), (0x4AF, 0), (0x6E, 10), (0x87, 208), (0x6F, 10), (0x88, 232), (0x71B, 10), (0x71D, 255)] : List (UInt16 × UInt8)).all
    (fun d => eqByte Smb.Bound.Sweep.Rise.arrival.g d.1 d.2) = true := by native_decide

/-- **At the exit pipe both goombas walk in their row.** -/
theorem _root_.Smb.Level.Room.Risen.rowed (h : Smb.Level.Room.Risen c) : Rowed c.p.ram := by
  have w {a : UInt16} {v : UInt8} (m : (a, v) ∈ ([(0x0F, 1), (0x16, 6), (0x1E, 0), (0x58, 0xF8), (0xCF, 0xB8), (0xB6, 1), (0x10, 1), (0x17, 6), (0x1F, 0), (0x59, 0xF8), (0xD0, 0xB8),
      (0xB7, 1)] : List (UInt16 × UInt8))) : c.p.ram a = v := h.fits.byte (List.all_eq_true.1 arrival_rows (a, v) m)
  constructor
  · refine ⟨.live, fun d hd => ?_⟩
    simp only [laneC, rowOn, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · show VS.mem _ (c.p.ram 0x0F) = true; rw [w (a := 0x0F) (v := 1) (by simp)]; decide
    · show VS.mem _ (c.p.ram 0x16) = true; rw [w (a := 0x16) (v := 6) (by simp)]; decide
    · show VS.mem _ (c.p.ram 0x1E) = true; rw [w (a := 0x1E) (v := 0) (by simp)]; decide
    · show VS.mem _ (c.p.ram 0x58) = true; rw [w (a := 0x58) (v := 0xF8) (by simp)]; decide
    · show VS.mem _ (c.p.ram 0xCF) = true; rw [w (a := 0xCF) (v := 0xB8) (by simp)]; decide
    · show VS.mem _ (c.p.ram 0xB6) = true; rw [w (a := 0xB6) (v := 1) (by simp)]; decide
  · refine ⟨.live, fun d hd => ?_⟩
    simp only [laneC, rowOn, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · show VS.mem _ (c.p.ram 0x10) = true; rw [w (a := 0x10) (v := 1) (by simp)]; decide
    · show VS.mem _ (c.p.ram 0x17) = true; rw [w (a := 0x17) (v := 6) (by simp)]; decide
    · show VS.mem _ (c.p.ram 0x1F) = true; rw [w (a := 0x1F) (v := 0) (by simp)]; decide
    · show VS.mem _ (c.p.ram 0x59) = true; rw [w (a := 0x59) (v := 0xF8) (by simp)]; decide
    · show VS.mem _ (c.p.ram 0xD0) = true; rw [w (a := 0xD0) (v := 0xB8) (by simp)]; decide
    · show VS.mem _ (c.p.ram 0xB7) = true; rw [w (a := 0xB7) (v := 1) (by simp)]; decide

/-- **Row 11 of the columns 184 to 187**, once it is drawn. -/
theorem new_told : ((List.range 4).all fun m => let l : Bed.Late := ⟨(cellOf rowHeight (24 + m)).toNat, 0, 0x54, []⟩
    Bed.tellsLate Open.soonSheet l (184 + m) && Bed.tellsLate Open.lastSheet l (184 + m)) = true := by native_decide
theorem new_drawn (h : Opened r) (g : Keel 0 r) {n : Nat} (lo : 24 ≤ n) (hi : n < 28) (s : 16 * (160 + n) < Scroll.screen r + 353) : r (cellOf rowHeight n) = 0x54 := by
  have t := List.all_eq_true.1 new_told (n - 24) (List.mem_range.2 (by omega))
  rw [show 24 + (n - 24) = n by omega, show 184 + (n - 24) = 160 + n by omega, Bool.and_eq_true] at t
  have e (a : UInt16) : a.toNat.toUInt16 = a := UInt16.ofNat_toNat
  have x := h.elim (fun h => Bed.late_cell t.1 Open.soon_placed h g s) fun h => Bed.late_cell t.2 Open.last_placed h g s
  simp only [e] at x
  exact x.trans (by decide)

/-- **A goomba in its row has floor under it**: after at most 401 movements it is not right of column 187, and as it is not far right of the screen, the loader has drawn that column. -/
theorem near_of {k : Foe} (hn : n ≤ 401) (h : Walker n r k) (w : Within k r) (o : Opened r) (g : Keel 0 r) (s : Screened r) : Close k r := fun on => by
  cases h with
  | off h => exact absurd on (lane_apart (q := .off) (by decide) h)
  | flag h => exact absurd on (lane_apart (q := .flag) (by decide) h)
  | dead h => exact absurd on (lane_apart (q := .dead) (by decide) h)
  | live _ p =>
    have a := p.low; have b := p.high; have i := w on s; have ed := s.2.2
    have x := (r k.pixel).toNat_lt; have f := (r k.force).toNat_lt; have pg := (r k.page).toNat_lt
    unfold foeFine foeSpot at a b
    have e : (r k.page &&& 1).toNat = (r k.page).toNat % 2 := by rw [UInt8.toNat_and]; exact Nat.and_one_is_mod _
    have col : columnOf (r k.page) (r k.pixel) < 28 ∧ 16 * (160 + columnOf (r k.page) (r k.pixel)) ≤ 256 * (r k.page).toNat + (r k.pixel).toNat + 8 := by unfold columnOf; rw [e]; omega
    by_cases c : columnOf (r k.page) (r k.pixel) < 24
    · exact .inl c
    · refine .inr ⟨col.1, new_drawn o g (Nat.le_of_not_lt c) col.1 ?_⟩
      have := screen_left r
      have : Scroll.screen r = 256 * (r 0x71A).toNat + (r 0x71C).toNat := by unfold Scroll.screen; omega
      omega

theorem busied_fine (b : Common.Busied n q c) : Fine c.p.ram := by
  have g := b.laid.timely.keel
  have p := b.toBare.placed
  have w := b.wide.high
  have l := b.left
  have e := screen_left c.p.ram
  refine ⟨?_, b.laid.opened, keel_few g, b.wide.hale, b.ready, g.gap.symm, by omega, by omega⟩
  rcases b.mode with ⟨_, m⟩ | ⟨m, lo, z⟩
  · exact .inl (.ctrl m.mode m.freeze m.size)
  · have u := (c.p.ram 0x747).toNat_lt
    by_cases h1 : (c.p.ram 0x747).toNat = 0xC9
    · exact .inr ⟨m, (0xA, 0xC9, 0xC9), by decide, within_iff.2 ⟨by show 201 ≤ _; omega, by show _ ≤ 201; omega⟩⟩
    · by_cases h2 : (c.p.ram 0x747).toNat ≤ 0xF0
      · exact .inl (.hurt ⟨m, within_iff.2 ⟨by show 202 ≤ _; omega, by show _ ≤ 240; omega⟩⟩ (z.imp id (·.1)))
      · exact .inr ⟨m, (0xA, 0xF1, 0xFF), by decide, within_iff.2 ⟨by show 241 ≤ _; omega, by show _ ≤ 255; omega⟩⟩

/-- **At the exit pipe**: he stands on it, `$CE` = `$90`, and his box has not been made. -/
theorem _root_.Smb.Level.Room.Risen.tracked (h : Smb.Level.Room.Risen c) : Tracked c.p.ram := by
  have w {a : UInt16} {v : UInt8} (m : (a, v) ∈ ([(0x49A, 9), (0x49B, 9), (0x70A, 0x28), (0x709, 0), (0x9F, 0), (0xB5, 1), (0xCE, 0x90), (0x4AD, 0), (0x4AF, 0), (0x6E, 10), (0x87, 208), (0x6F, 10), (0x88, 232), (0x71B, 10), (0x71D, 255)] : List (UInt16 × UInt8))) : c.p.ram a = v :=
    h.fits.byte (List.all_eq_true.1 arrival_his (a, v) m)
  have near : Within 0 c.p.ram ∧ Within 1 c.p.ram := by
    constructor <;> intro _ _
    · show 256 * (c.p.ram 0x6E).toNat + (c.p.ram 0x87).toNat < _
      rw [w (a := 0x6E) (v := 10) (by simp), w (a := 0x87) (v := 208) (by simp), w (a := 0x71B) (v := 10) (by simp), w (a := 0x71D) (v := 255) (by simp)]; decide
    · show 256 * (c.p.ram 0x6F).toNat + (c.p.ram 0x88).toNat < _
      rw [w (a := 0x6F) (v := 10) (by simp), w (a := 0x88) (v := 232) (by simp), w (a := 0x71B) (v := 10) (by simp), w (a := 0x71D) (v := 255) (by simp)]; decide
  refine ⟨h.rowed, ⟨w (by simp), w (by simp)⟩, near, .new (w (by simp)) (w (by simp)) (w (by simp)) (by rw [w (a := 0xCE) (v := 0x90) (by simp)]; decide) (.inl (w (by simp))), ?_⟩
  refine ⟨[(0x4AD, bytes (· < 0xC6)), (0x4AF, bytes (· < 0xC6))], List.mem_append_left _ List.mem_cons_self, has_cons ?_ (has_cons ?_ has_nil)⟩
  · rw [w (a := 0x4AD) (v := 0) (by simp)]; decide
  · rw [w (a := 0x4AF) (v := 0) (by simp)]; decide

/-- His screen's edges. -/
theorem busied_screened (b : Common.Busied n q c) : Screened c.p.ram := by
  have e := b.wide.hale.firm.edge
  simp only [Stride.edge, Bool.and_eq_true, beq_iff_eq] at e
  have e := e.1
  have lo := b.wide.low; have hi := b.wide.high
  have E (a b : UInt8) : Smb.Bound.SpeedLink.pos16 a b = a.toUInt16 * 256 + b.toUInt16 := by simp only [Smb.Bound.SpeedLink.pos16]; bv_decide
  have b1 := (c.p.ram 0x71A).toNat_lt; have b2 := (c.p.ram 0x71B).toNat_lt; have b3 := (c.p.ram 0x71C).toNat_lt; have b4 := (c.p.ram 0x71D).toNat_lt
  have l : (hc c.p.ram).L.toNat = 256 * (c.p.ram 0x71A).toNat + (c.p.ram 0x71C).toNat := by
    simp only [hc, HC.L, E, UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, UInt16.toNat_ofNat]; omega
  have r : (hc c.p.ram).R.toNat = 256 * (c.p.ram 0x71B).toNat + (c.p.ram 0x71D).toNat := by
    simp only [hc, HC.R, E, UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, UInt16.toNat_ofNat]; omega
  have k := congrArg UInt16.toNat e
  rw [UInt16.toNat_add, show (255 : UInt16).toNat = 255 from rfl] at k
  rw [l] at lo hi k
  rw [r] at k
  exact ⟨UInt8.lt_iff_toNat_lt.2 (by show _ < 64; omega), by omega, by omega⟩

/-- What is carried: no power-up, and `Tracked`. -/
def Laned : Smb.Level.Cls := fun q c => Prize.NoUp c.p.ram ∧ (q ≤ 1416 → Tracked c.p.ram)

/-- **One tick of the common class**, up to charge 1415. -/
theorem Laned.tick (hq : q ≤ 1415) (s : Laned q c) (b : Common.Busied n q c) (t : Tick oneOne c 1 c') :
    Rowed c'.p.ram ∧ Sized c'.p.ram ∧ (Within 0 c'.p.ram ∧ Within 1 c'.p.ram) ∧ (c'.p.ram 0x0E = 8 ∨ c'.p.ram 0x0E = 0xA → Caught c'.p.ram) ∧
      (Stays c.p.ram → c.p.ram 0x9F < 0x80 → c.p.ram 0x791 = 0 → c'.p.ram 0x0E = 8 → c'.p.ram 0x9F = 0xFC → 0xA6 ≤ (c'.p.ram 0xCE).toNat ∧ c'.p.ram 0xB5 = 1) := by
  have k := b.roamed.clock
  have T := s.2 (by omega)
  have G := b.laid.timely.keel
  have E := busied_screened b
  exact lane_tick b.roamed.entry (busied_fine b) T ⟨near_of (by omega) b.roamed.herd.zero T.near.1 b.laid.opened G E, near_of (by omega) b.roamed.herd.one T.near.2 b.laid.opened G E⟩ b.roamed.herd.others s.1 t

/-- **It is carried.** -/
theorem laned_kept : Common.Kept Laned where
  start _ _ h := ⟨h.no_up, fun _ => h.tracked⟩
  next hq s b t o := ⟨Common.kept_no_up.next hq s.1 b t o, fun h => by
    obtain ⟨r, z, w, k, _⟩ := s.tick (by omega) b t
    exact ⟨r, z, w, k o⟩⟩

/-- `$9F` = `$FC` in who has not jumped since the exit pipe: at most 24 pixels above `$A0`. -/
theorem Pace.tall (p : Pace r) (f : Steer.Fresh r) (e : r 0x9F = 0xFC) : 0x8800 ≤ Arcs.drop r := by
  have no {v : UInt8} (h : r 0x9F = v) (n : v ≠ 0xFC := by decide) : 0x8800 ≤ Arcs.drop r := absurd (h.symm.trans e) n
  have big : (r 0x9F).toNat = 252 := by rw [e]; rfl
  cases p with
  | lept h => rw [f.1] at h; exact absurd h (by decide)
  | new _ _ _ _ v => exact v.elim no no
  | fall _ v => omega
  | fast _ v => exact v.elim no no
  | slow _ v => omega
  | climb _ i hi _ _ y low => rw [Arcs.drop_ce y]; omega

/-- **`Remains.tall`**, up to charge 1415. -/
theorem Laned.tall (hq : q ≤ 1415) (s : Laned q c) (b : Common.Busied n q c) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8) (f : Steer.Fresh c'.p.ram) (e : c'.p.ram 0x9F = 0xFC) :
    0x8800 ≤ Arcs.drop c'.p.ram := ((s.tick hq b t).2.2.2.1 (.inl e8)).pace.tall f e

/-- **`Remains.low` but for the place**, up to charge 1415. -/
theorem Laned.low {B : Nat} (hB : B < 801280) (hq : q ≤ 1415) (s : Laned q c) (h : Common.Healing Common.Raised B n q c) (t : Tick oneOne c 1 c') (e8 : c'.p.ram 0x0E = 8) (e : c'.p.ram 0x9F = 0xFC)
    (d : c.p.ram 0x9F < 0x80) : 0xA6 ≤ c'.p.ram 0xCE ∧ c'.p.ram 0xB5 = 1 := by
  have w := (s.tick hq (Common.Sick.busied hB (.inr (.inr h))) t).2.2.2.2 ⟨h.task, (0xA, 0xC9, 0xC9), by decide, by rw [h.count]; decide⟩ d h.stomps e8 e
  exact ⟨UInt8.le_iff_toNat_le.2 w.1, w.2⟩

#print axioms Smb.Level.Room.Risen.tracked
#print axioms lane_tick
#print axioms laned_kept
#print axioms Laned.tall
#print axioms Laned.low
end Smb.Level.Surface.Lanes
