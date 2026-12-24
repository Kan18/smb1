import Smb.Level.Surface.LaneFloor0
import Smb.Level.Surface.LaneFloor1
import Smb.Level.Surface.LaneFloor2
import Smb.Level.Surface.LaneTurns
import Smb.Level.Surface.HitEnd
import Smb.Level.Surface.LaneDead
import Smb.Level.Surface.LaneArea
import Smb.Level.Surface.LaneWithin

/-!
# Both goombas in their lanes through their own turns

`Lane k r`: slot `k` holds a goomba in its row, a defeated one, nothing, or the star flag. `Floored k r`: a goomba in its row has the floor's tile `$54` under it. `turn0` and `turn1`: a turn from
`$AF05` to `$AF08` keeps `Lane` for both slots, if its own goomba is `Floored`. Whatever Mario is doing. Behind slot 0's turn row 11 is still floor (`Soled`), for slot 1.

`Hold h r r'`: what the second half of a frame does to his height and his speed. `h` is one of `kinds`, a case in which no stomp is possible, or nothing.
-/
namespace Smb.Level.Surface.Lanes
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

variable {r r' : Ram} {c : Plan.Core} {k : Foe}

/-- **In its row, defeated, gone, or the star flag.** -/
def Lane (k : Foe) (r : Ram) : Prop := ∃ q : Cls, Has (laneC k q) r
/-- The floor under it, if it is in its row. -/
def Floored (k : Foe) (r : Ram) : Prop := Has (rowOn k rowHeight) r → r (tileUnder k rowHeight r) = 0x54

/-- What `Lane` reads. -/
def laneCells (k : Foe) : List UInt16 := [k.on, k.kind, k.state, k.speed, k.top, k.sheet]
/-- What `Floored` reads besides. -/
def floorCells (k : Foe) : List UInt16 := [k.page, k.pixel] ++ rowEleven

theorem laneC_cells : ∀ k : Foe, ∀ q : Cls, ∀ d ∈ laneC k q, d.1 ∈ laneCells k := by
  intro k q d hd
  cases q <;> simp only [laneC, offFoe, flagC, deadFoe, rowOn, List.mem_cons, List.not_mem_nil, or_false] at hd
  · subst hd; simp [laneCells]
  · rcases hd with rfl | rfl <;> simp [laneCells]
  · rcases hd with rfl | rfl | rfl <;> simp [laneCells]
  · rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [laneCells]

theorem Lane.same (h : Lane k r) (e : ∀ a ∈ laneCells k, r' a = r a) : Lane k r' :=
  h.imp fun q h => h.same fun d hd => e _ (laneC_cells k q d hd)

theorem tile_same (e : ∀ a ∈ floorCells k, r' a = r a) : r' (tileUnder k rowHeight r') = r (tileUnder k rowHeight r) := by
  have t : tileUnder k rowHeight r' = tileUnder k rowHeight r := by unfold tileUnder; rw [e k.page (by simp [floorCells]), e k.pixel (by simp [floorCells])]
  rw [t]
  exact e _ (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 (Nat.mod_lt _ (by decide)), rfl⟩))

theorem Floored.same (h : Floored k r) (e : ∀ a ∈ floorCells k, r' a = r a) (m : ∀ d ∈ rowOn k rowHeight, r' d.1 = r d.1) : Floored k r' := fun g => by
  rw [tile_same e]; exact h (g.same fun d hd => (m d hd).symm)

/-! ## What happens to him -/

/-- **His cells from the enemies on**: `$9F` is as it was, or `$FC`; and `h` holds still, or `D`: he is dying. -/
structure HoldTo (D h : Cells) (r r' : Ram) : Prop where
  same : ∀ a ∈ hisS, r' a = r a
  fall : r' 0x9F = r 0x9F ∨ r' 0x9F = 0xFC
  kind : Has h r' ∨ Has D r'
abbrev Hold := HoldTo downC

variable {h D : Cells}

def Mine (h : Cells) : Prop := ∀ d ∈ h, d.1 ∈ still
theorem kind_cells {h : Cells} (hk : h ∈ kinds) : Mine h := by
  have := List.all_eq_true.1 (by native_decide : (kinds.all fun h => h.all fun d => still.contains d.1) = true) h hk
  exact fun d hd => by simpa using List.all_eq_true.1 this d hd
theorem down_kind : downC ∈ kinds := by simp [kinds]
theorem still_his : ∀ a ∈ hisS, a ∈ still := fun a ha => List.mem_append_left _ ha

theorem HoldTo.start (g : Has h r) : HoldTo D h r r := ⟨fun _ _ => rfl, .inl rfl, .inl g⟩
theorem HoldTo.keep {q : Ram} (H : HoldTo D h r q) (hk : Mine h) (hD : Mine D) (e : ∀ a ∈ still, r' a = q a) : HoldTo D h r r' :=
  ⟨fun a ha => (e a (still_his a ha)).trans (H.same a ha), by rw [e 0x9F (by decide)]; exact H.fall,
    H.kind.imp (fun g => g.same fun d hd => e _ (hk d hd)) fun g => g.same fun d hd => e _ (hD d hd)⟩
/-- A step from whichever case he is in. -/
theorem HoldTo.step {q : Ram} (H : HoldTo D h r q) {k : Cells} (hk : k = h ∨ k = D) (g : HoldTo D k q r') : HoldTo D h r r' :=
  ⟨fun a ha => (g.same a ha).trans (H.same a ha), g.fall.elim (fun e => by rw [e]; exact H.fall) .inr, g.kind.elim (fun g => hk.elim (fun e => .inl (e ▸ g)) fun e => .inr (e ▸ g)) .inr⟩
theorem HoldTo.now {q : Ram} (H : Hold h r q) (hk : h ∈ kinds) : ∃ k ∈ kinds, (k = h ∨ k = downC) ∧ Has k q :=
  H.kind.elim (fun g => ⟨h, hk, .inl rfl, g⟩) fun g => ⟨downC, down_kind, .inr rfl, g⟩

/-- Both goombas have the small box. -/
def Sized (r : Ram) : Prop := r 0x49A = 9 ∧ r 0x49B = 9
theorem Sized.same (h : Sized r) (e : ∀ a ∈ sizes, r' a = r a) : Sized r' := ⟨(e _ (by decide)).trans h.1, (e _ (by decide)).trans h.2⟩
theorem Sized.cell {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) (h : Sized r) : Has (sizeC k) r := fun d hd => by
  rw [List.mem_singleton.1 hd]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · show VS.mem _ (r 0x49A) = true; rw [h.1]; decide
  · show VS.mem _ (r 0x49B) = true; rw [h.2]; decide

/-! ## The turn between `$C8E0` and `$D6D5` -/

theorem box_cells {b : Cells} (hb : b ∈ boxesC k) : ∀ d ∈ b, d.1 ∈ (boxOf k 0 0 .top).map (·.1) := by
  intro d hd
  simp only [boxesC, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> simp only [boxOf, List.mem_cons, List.not_mem_nil, or_false] at hd <;> rcases hd with rfl | rfl | rfl <;> simp [boxOf]

/-- **The turn of a goomba in its row**, from the checks. -/
theorem own_turn {tl : Cells} {m : List UInt16} (hk : k ∈ ([0, 1] : List Foe)) (T : turnOk k tl m = true) (F : floorsOk k tl m = true) (h0 : late.Turn k tl 0xC8E0 c)
    (g : Has (rowOn k rowHeight) c.p.ram) (e : c.p.ram (tileUnder k rowHeight c.p.ram) = 0x54) (sz : Sized c.p.ram) (hh : h ∈ kinds) (G : Has h c.p.ram)
    (pl : ((rowStay k).all fun q => kinds.all fun h => plain (q ++ (tl ++ h))) = true) :
    Thru late.spec V c fun c' => late.Turn k tl 0xD6D5 c' ∧ InRow k rowHeight c'.p.ram ∧ (∀ a ∈ m, c'.p.ram a = c.p.ram a) ∧ Hold h c.p.ram c'.p.ram ∧ Within k c'.p.ram := by
  simp only [turnOk, Bool.and_eq_true] at T
  obtain ⟨⟨⟨d, t⟩, v⟩, u⟩ := T
  refine (Area.steps d h0 (g.app (sz.cell hk))).bind fun c1 ⟨t1, ⟨q1, hq1, g1⟩, e1⟩ => ?_
  obtain ⟨b1, hb1, rfl⟩ := List.mem_map.1 hq1
  have at_ (a : UInt16) (ha : a ∈ standing k rowHeight) : c1.p.ram a = c.p.ram a := e1 a (List.mem_append_right _ ha)
  obtain ⟨b, hb, w, col⟩ := berth_of k c1.p.ram
  have cb : b.column < 32 := by rw [col]; exact Nat.mod_lt _ (by decide)
  have tile : c1.p.ram (cellOf rowHeight b.column) = 0x54 := by
    rw [at_ _ (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 cb, rfl⟩)), col, at_ k.page (by simp [standing]), at_ k.pixel (by simp [standing])]; exact e
  refine (Area.steps (List.all_eq_true.1 F b hb) t1 (Has.app (Has.left g1) (w.app fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, tile]))).bind fun c2 ⟨t2, ⟨q2, hq2, g2⟩, e2⟩ => ?_
  have m2 (a : UInt16) (ha : a ∈ m ++ still) : c2.p.ram a = c.p.ram a := (e2 a (List.mem_append_left _ ha)).trans (e1 a (List.mem_append_left _ ha))
  have H2 : Hold h c.p.ram c2.p.ram := (HoldTo.start G).keep (kind_cells hh) (kind_cells down_kind) fun a ha => m2 a (List.mem_append_right _ ha)
  have G2 : Has h c2.p.ram := G.same fun d hd => m2 _ (List.mem_append_right _ (kind_cells hh d hd))
  have B2 : Has b1 c2.p.ram := (Has.right g1).same fun d hd => e2 _ (List.mem_append_right _ (box_cells hb1 d hd))
  -- the touch
  refine Thru.bind (Q := fun c3 => late.Turn k tl 0xC8FA c3 ∧ (∃ q ∈ rowStay k, Known q c3.p.ram) ∧ (∀ a ∈ m, c3.p.ram a = c.p.ram a) ∧ Hold h c.p.ram c3.p.ram) ?_
    fun c3 ⟨t3, ⟨q3, hq3, g3⟩, e3, H3⟩ => (Area.steps (List.all_eq_true.1 v q3 hq3) t3 g3).bind fun c4 ⟨t4, k4, e4⟩ => (cull_run hk u t4 k4).mono fun c5 ⟨t5, k5, w5, e5⟩ =>
      have e : ∀ a ∈ m ++ still, c5.p.ram a = c3.p.ram a := fun a ha => (e5 a ha).trans (e4 a ha)
      ⟨t5, k5, fun a ha => (e a (List.mem_append_left _ ha)).trans (e3 a ha), H3.keep (kind_cells hh) (kind_cells down_kind) fun a ha => e a (List.mem_append_right _ ha), w5⟩
  have H0 : Here 0xC8F7 0xF7 (.set [k.x]) c2 := ⟨t2.here, t2.flags, t2.mem, by simp [VS.mem, t2.slot]⟩
  refine (Area.trip (js := []) late_limits (Area.routine late_loader) _ _ _ _ (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 t h hh) q2 hq2) b1 hb1) (.inl ⟨List.mem_singleton.2 rfl, rfl⟩)
    (H0.fit (Has.sort (Has.app g2 (B2.app (t2.tail.app G2))))) trivial).mono ?_
  intro c3 T
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    obtain ⟨y, hy, ft⟩ := box
    obtain ⟨q3, hq3, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨h', hh', rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, k1⟩ := Here.of_fit ft
    have hd : h' ∈ kinds ∧ (h' = h ∨ h' = downC) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
      rcases hh' with rfl | rfl
      · exact ⟨hh, .inl rfl⟩
      · exact ⟨down_kind, .inr rfl⟩
    have k1 : Has (q3 ++ (tl ++ h')) c3.p.ram := k1.unsort (List.all_eq_true.1 (List.all_eq_true.1 pl q3 hq3) h' hd.1)
    have st : ({ held := m ++ hisS, loose := fcC } : Follow).Still c2.p.ram c3.p.ram := t.2
    refine ⟨⟨h1.here, h1.flags, by simpa [VS.mem] using h1.x, h1.mem, k1.right.left⟩, ⟨q3, hq3, k1.left⟩,
      fun a ha => (st.1 a (List.mem_append_left _ ha)).trans (m2 a (List.mem_append_left _ ha)), ?_⟩
    refine ⟨fun a ha => (st.1 a (List.mem_append_right _ ha)).trans (H2.same a ha), ?_, hd.2.elim (fun e => .inl (by rw [← e]; exact k1.right.right)) fun e => .inr (by rw [← e]; exact k1.right.right)⟩
    rcases st.2 (0x9F, .set [0xFC]) (List.mem_singleton.2 rfl) with e | e
    · rw [e]; exact H2.fall
    · exact .inr (by simpa [VS.mem] using e)

/-! ## From `$AF05` to `$AF08` -/

theorem touch_plain : ([0, 1] : List Foe).all (fun k => [[], pace0].all fun w => (rowStay k).all fun q => kinds.all fun h => plain (q ++ (turnTl k w ++ h))) = true := by native_decide
theorem tl_plain : ([0, 1] : List Foe).all (fun k => plain (rowTail k ++ modeC) && plain ([] ++ (turnC k ++ modeC))) = true := by native_decide

theorem lane_of (h : InRow k rowHeight r) : Lane k r := by
  obtain ⟨q, hq, w⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨.live, w⟩
  · exact ⟨.dead, w⟩
  · exact ⟨.off, w⟩

/-- The same with the ways in and out. `w`: more that holds all through it. -/
theorem goomba_turn (hk : k ∈ ([0, 1] : List Foe)) {w : Cells} (hw' : w ∈ [[], pace0]) {m : List UInt16} (T : turnOk k (turnTl k w) m = true) (F : floorsOk k (turnTl k w) m = true)
    (hw : ∀ d ∈ w, d.1 ∈ allHeld.held) (hm : ∀ a ∈ saved, a ∈ m)
    (at0 : Here 0xAF05 0xF9 (.set [k.x]) c) (t : Has (turnC k ++ modeC) c.p.ram) (tw : Has w c.p.ram) (f : Floored k c.p.ram)
    (g : Has (rowOn k rowHeight) c.p.ram) (sz : Sized c.p.ram) (hh : h ∈ kinds) (G : Has h c.p.ram) :
    Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧ Has (turnC k ++ modeC) c'.p.ram ∧ Has w c'.p.ram ∧ Lane k c'.p.ram ∧
      (∀ a ∈ m, a ∈ allHeld.held → c'.p.ram a = c.p.ram a) ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ Hold h c.p.ram c'.p.ram ∧ Within k c'.p.ram := by
  have pl := List.all_eq_true.1 tl_plain k hk
  simp only [Bool.and_eq_true] at pl
  have hst : ∀ a ∈ still, a ∈ allHeld.held := fun a ha => mem_of (by native_decide) ha
  have cells : ∀ a ∈ laneCells k ++ floorCells k, a ∈ allHeld.held := fun a ha =>
    mem_ofs (l := fun k => laneCells k ++ floorCells k) (m := fun _ => allHeld.held) (by native_decide) hk ha
  have into {q : Cells} (hq : q ∈ [rowOn k rowHeight, deadFoe k]) (g : Has q c.p.ram) :
      Thru late.spec V c fun c' => late.Turn k (turnTl k w) 0xC8E0 c' ∧ (∀ a ∈ allHeld.held, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a :=
    (way (l := q ++ (turnC k ++ modeC)) (l' := rowTail k ++ modeC) (List.all_eq_true.1 (List.all_eq_true.1 intos k hk) q hq) at0 (g.app t)).mono fun c1 ⟨h1, t1, e1, s1⟩ => by
      have t1 := t1.unsort pl.1
      exact ⟨⟨h1.here, h1.flags, by simpa [VS.mem] using h1.x, h1.mem, t1.left.app (t1.right.app (tw.same fun d hd => e1 _ (hw d hd)))⟩, e1, s1⟩
  suffices W : Thru late.spec V c fun c' => late.Turn k (turnTl k w) 0xD6D5 c' ∧ InRow k rowHeight c'.p.ram ∧ (∀ a ∈ m, a ∈ allHeld.held → c'.p.ram a = c.p.ram a) ∧
      (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ Hold h c.p.ram c'.p.ram ∧ Within k c'.p.ram by
    refine W.bind fun c2 ⟨T2, r2, e2, s2, H2, w2⟩ => ?_
    have t2 : Has (rowTail k ++ (modeC ++ w)) c2.p.ram := T2.tail
    refine (way (l := rowTail k ++ modeC) (l' := [] ++ (turnC k ++ modeC)) (List.all_eq_true.1 backs k hk) (⟨T2.here, T2.flags, T2.mem, by simp [VS.mem, T2.slot]⟩ : Here 0xD6D5 0xF7 (.set [k.x]) c2)
      (t2.left.app t2.right.left)).mono fun c3 ⟨h3, t3, e3, s3⟩ => ?_
    exact ⟨h3, t3.unsort pl.2, t2.right.right.same fun d hd => e3 _ (hw d hd), (lane_of r2).same fun a ha => e3 a (cells a (List.mem_append_left _ ha)),
      fun a ha hb => (e3 a hb).trans (e2 a ha hb), fun a ha => (s3 a ha).trans (s2 a ha), H2.keep (kind_cells hh) (kind_cells down_kind) fun a ha => e3 a (hst a ha),
      w2.keep fun a ha => e3 a (mem_ofs (l := withinCells) (m := fun _ => allHeld.held) (by native_decide) hk ha)⟩
  have fin {c1 : Plan.Core} (e1 : ∀ a ∈ allHeld.held, c1.p.ram a = c.p.ram a) (s1 : ∀ a ∈ saved, c1.p.ram a = c.p.ram a)
      (R : Thru late.spec V c1 fun c' => late.Turn k (turnTl k w) 0xD6D5 c' ∧ InRow k rowHeight c'.p.ram ∧ (∀ a ∈ m, c'.p.ram a = c1.p.ram a) ∧ Hold h c1.p.ram c'.p.ram ∧ Within k c'.p.ram) :
      Thru late.spec V c1 fun c' => late.Turn k (turnTl k w) 0xD6D5 c' ∧ InRow k rowHeight c'.p.ram ∧ (∀ a ∈ m, a ∈ allHeld.held → c'.p.ram a = c.p.ram a) ∧
        (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧ Hold h c.p.ram c'.p.ram ∧ Within k c'.p.ram :=
    R.mono fun _ ⟨T, i, e, H, w⟩ => ⟨T, i, fun a ha hb => (e a ha).trans (e1 a hb), fun a ha => (e a (hm a ha)).trans (s1 a ha), ((HoldTo.start G).keep (kind_cells hh) (kind_cells down_kind) fun a ha => e1 a (hst a ha)).step (.inl rfl) H, w⟩
  refine (into (by simp) g).bind fun c1 ⟨T1, e1, s1⟩ => fin e1 s1 (own_turn hk T F T1 (g.same fun d hd => e1 _ (cells _ (List.mem_append_left _ (laneC_cells k .live d hd)))) ?_
    (sz.same fun a ha => e1 a (mem_of (by native_decide) ha)) hh (G.same fun d hd => e1 _ (hst _ (kind_cells hh d hd))) (List.all_eq_true.1 (List.all_eq_true.1 touch_plain k hk) w hw'))
  rw [tile_same fun a ha => e1 a (cells a (List.mem_append_right _ ha))]; exact f g

/-- What is defeated or gone is not in its row. -/
theorem lane_apart {q : Cls} (n : q ≠ .live) (h : Has (laneC k q) r) : ¬ Has (rowOn k rowHeight) r := fun g => by
  have on := g (k.on, .set [1]) (by simp [rowOn])
  have kd := g (k.kind, .set [6]) (by simp [rowOn])
  have st := g (k.state, .set [0, 4]) (by simp [rowOn])
  simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at on kd st
  cases q with
  | live => exact n rfl
  | off => have := h (k.on, .set [0]) (by simp [laneC, offFoe]); simp [VS.mem, on] at this
  | flag => have := h (k.kind, .set [0x31]) (by simp [laneC, flagC]); simp [VS.mem, kd] at this
  | dead =>
    have := h (k.state, .set [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]) (by simp [laneC, deadFoe])
    rcases st with e | e <;> simp [VS.mem, e] at this

/-- **A defeated goomba's turn**, in any area that is `late` with more known. -/
theorem dead_turn {A : Area} {hints : String} {m : List UInt16} (sp : A.spec = late.spec) (wd : A.widensTo late = true) (T : (deadKinds k).all (deadOk A k hints m) = true)
    (low : (still ++ m).all (· < 0x800) = true) (h : Here 0xAF05 0xF9 (.set [k.x]) c) (mm : A.Mem c.p.ram) (t : Has (turnC k ++ modeC) c.p.ram) (g : Has (deadFoe k) c.p.ram) :
    Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧ A.Mem c'.p.ram ∧ Has (turnC k ++ modeC) c'.p.ram ∧ (Lane k c'.p.ram ∧ ¬ Has (rowOn k rowHeight) c'.p.ram) ∧ (∀ a ∈ m, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ still, c'.p.ram a = c.p.ram a := by
  obtain ⟨b, hb⟩ := highs_all (c.p.ram (Foe.high k))
  have md : anyV.mem (c.p.ram 0x0E) = true := t.right (0x0E, _) (List.mem_singleton.2 rfl)
  obtain ⟨l, hl, kl⟩ : ∃ l ∈ deadKinds k, Has l c.p.ram := by
    have bb : b ∈ ([0, 1, 2] : List (Fin 3)) := (by decide : ∀ b : Fin 3, b ∈ ([0, 1, 2] : List (Fin 3))) b
    have hi : Has [(Foe.high k, highs b)] c.p.ram := fun d hd => by rw [List.mem_singleton.1 hd]; exact hb
    have go {m : Cells} (hm : m ∈ [ctrlC, Hits.outC, otherC]) (h : Has m c.p.ram) : ∃ l ∈ deadKinds k, Has l c.p.ram :=
      ⟨_, List.mem_flatMap.2 ⟨m, hm, List.mem_map.2 ⟨b, bb, rfl⟩⟩, h.app hi⟩
    simp only [anyV, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at md
    rcases md with e | e | e | e | e | e | e | e
    · exact go (m := otherC) (by simp) fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, e]
    · exact go (m := otherC) (by simp) fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, e]
    · exact go (m := otherC) (by simp) fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, e]
    · exact go (m := ctrlC) (by simp) fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, e]
    all_goals exact go (m := Hits.outC) (by simp) fun d hd => by rw [List.mem_singleton.1 hd]; simp [VS.mem, Hits.outV, e]
  have hp := List.all_eq_true.1 T l hl
  unfold deadOk famOf at hp
  have hw : ∀ a ∈ still ++ m, inRanges (allBut (still ++ m)) a = false := fun a ha => allBut_kept ha
  generalize allBut (still ++ m) = w at hp hw
  rw [← sp]
  refine (Area.did hp (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) h.here h.flags h.x ((kl.app g).app t.left).sort mm).mono ?_
  rintro c' ⟨a, hx, l', hl', post⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl'
  have post : Has (q ++ turnC k) c'.p.ram := post
  have same : ∀ i ∈ still ++ m, c'.p.ram i = c.p.ram i := fun i hi => a.same i (of_decide_eq_true (List.all_eq_true.1 low i hi)) (hw i hi)
  refine ⟨⟨a.here, a.flags, a.mem.widen wd, hx⟩, a.mem, post.right.app (t.right.same fun d hd => by rw [List.mem_singleton.1 hd]; exact same _ (List.mem_append_left _ (by decide))), ?_,
    fun i hi => same i (List.mem_append_right _ hi), fun i hi => same i (List.mem_append_left _ hi)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨⟨.off, post.left⟩, lane_apart (q := .off) (by decide) post.left⟩
  · exact ⟨⟨.dead, post.left⟩, lane_apart (q := .dead) (by decide) post.left⟩

/-- An empty slot, and the star flag. -/
theorem idle_turn {w : Cells} {m : List UInt16} (T : idleOk k w m = true) (low : (still ++ m).all (· < 0x800) = true) (h : Here 0xAF05 0xF9 (.set [k.x]) c)
    (t : Has (turnC k ++ (modeC ++ w)) c.p.ram) {q : Cells} (hq : q ∈ [offFoe k, flagC k]) (g : Has q c.p.ram) :
    Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧ Has (turnC k ++ (modeC ++ w)) c'.p.ram ∧ Has q c'.p.ram ∧ ∀ a ∈ still ++ m, c'.p.ram a = c.p.ram a := by
  refine (across (List.all_eq_true.1 T q hq) low (List.mem_singleton.2 rfl) h (g.app t).sort).mono ?_
  rintro c' ⟨h', ⟨l, hl, post⟩, same⟩
  obtain rfl : l = q ++ (turnC k ++ (modeC ++ w)) := by simpa [tailCase] using hl
  exact ⟨h', post.right, post.left, same⟩

/-! ## Row 11 -/

/-- **What is known of row 11**: floor in the columns 160 to 183, floor or nothing in 184 to 191. -/
def Soled (r : Ram) : Prop := Has soleC r
theorem sole_cells : ∀ d ∈ soleC, d.1 ∈ rowEleven := by
  have : (soleC.all fun d => rowEleven.contains d.1) = true := by native_decide
  exact fun d hd => by simpa using List.all_eq_true.1 this d hd
theorem Soled.same (h : Soled r) (e : ∀ a ∈ rowEleven, r' a = r a) : Soled r' := Has.same h fun d hd => e _ (sole_cells d hd)
theorem sole_mem {A : Area} (h : (soleC.all fun d => (gAt A.G d.1).sub d.2) = true) (m : A.Mem r) : Soled r := fun d hd => VS.sub_sound (List.all_eq_true.1 h d hd) (m.glob d.1)

/-- If it is in its row, the goomba's middle is over one of the columns 160 to 183, or over 184 to 187 with the floor drawn there. -/
def Close (k : Foe) (r : Ram) : Prop := Has (rowOn k rowHeight) r →
  columnOf (r k.page) (r k.pixel) < 24 ∨ columnOf (r k.page) (r k.pixel) < 28 ∧ r (cellOf rowHeight (columnOf (r k.page) (r k.pixel))) = 0x54
theorem new_floor : ∀ n < 28, ¬ n < 24 → cellOf rowHeight n ∈ newFloor := by decide
theorem Close.same (h : Close k r) (on : Has (rowOn k rowHeight) r' → Has (rowOn k rowHeight) r) (p : r' k.page = r k.page) (x : r' k.pixel = r k.pixel) (e : ∀ a ∈ newFloor, r' a = r a) : Close k r' := fun g => by
  rw [p, x]
  by_cases s : columnOf (r k.page) (r k.pixel) < 24
  · exact .inl s
  · obtain ⟨a, b⟩ := (h (on g)).resolve_left s
    exact .inr ⟨a, by rw [e _ (new_floor _ a s)]; exact b⟩
theorem close_floor : ∀ n < 24, (cellOf rowHeight n, VS.set [0x54]) ∈ soleC := by
  have : ∀ n < 24, ∃ a ∈ Bed.early, a.toUInt16 = cellOf rowHeight n := by native_decide
  exact fun n h => have ⟨a, ha, e⟩ := this n h; List.mem_append_left _ (List.mem_map.2 ⟨a, ha, by rw [e]⟩)
theorem Close.floored (h : Close k r) (s : Soled r) : Floored k r := fun g => by
  rcases h g with h | h
  · have : (VS.set [0x54]).mem (r (tileUnder k rowHeight r)) = true := s _ (close_floor _ h)
    simpa [VS.mem] using this
  · exact h.2

/-! ## Slot 0 and slot 1 -/

theorem edge_his : ∀ a ∈ edges, a ∈ hisS := by decide
theorem edge_still : ∀ a ∈ edges, a ∈ still := by decide

/-- What a turn of slot `k` leaves, but for the other slot. -/
structure Turned (h : Cells) (k : Foe) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAF08 0xF9 (.set [k.x]) c
  tl : Has (turnC k ++ modeC) c.p.ram
  lane : Lane k c.p.ram
  looks : ∀ a ∈ looks, c.p.ram a = r a
  saved : ∀ a ∈ saved, c.p.ram a = r a
  sized : Sized c.p.ram
  hold : Hold h r c.p.ram
  near : Within k c.p.ram

/-- **Slot 0's turn.** Slot 1 stays, and row 11 is as it was. -/
theorem turn0 (h0 : Here 0xAF05 0xF9 (.set [(0 : Foe).x]) c) (t : Has (turnC 0 ++ modeC) c.p.ram) (l : Lane 0 c.p.ram) (s : Soled c.p.ram) (f : Close 0 c.p.ram)
    (sz : Sized c.p.ram) (hh : h ∈ kinds) (G : Has h c.p.ram) :
    Thru late.spec V c fun c' => Turned h 0 c.p.ram c' ∧ (∀ a ∈ [Foe.top 1, Foe.sheet 1] ++ wholeOf 1, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ rowEleven, c'.p.ram a = c.p.ram a := by
  have idle {q : Cells} (hq : q ∈ [offFoe 0, flagC 0]) (g : Has q c.p.ram) (u : ∀ r, Has q r → Lane 0 r ∧ ¬ Has (rowOn 0 rowHeight) r) : Thru late.spec V c fun c' => Turned h 0 c.p.ram c' ∧
      (∀ a ∈ [Foe.top 1, Foe.sheet 1] ++ wholeOf 1, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ rowEleven, c'.p.ram a = c.p.ram a :=
    (idle_turn (w := []) idles0 (by native_decide) h0 (by simpa using t) hq g).mono fun c' ⟨h', t', g', e⟩ => by
      have e {l : List UInt16} (hl : (l.all fun a => (still ++ mates0).contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha => e a (mem_of hl ha)
      exact ⟨⟨h', by simpa using t', (u _ g').1, e (by native_decide), e (by native_decide), sz.same (e (by native_decide)), (HoldTo.start G).keep (kind_cells hh) (kind_cells down_kind) (e (by decide)), .none (u _ g').2⟩,
        e (by native_decide), e (by native_decide)⟩
  obtain ⟨q, g⟩ := l
  cases q with
  | off => exact idle (q := offFoe _) (by simp) g fun _ h => ⟨⟨.off, h⟩, lane_apart (q := .off) (by decide) h⟩
  | flag => exact idle (q := flagC _) (by simp) g fun _ h => ⟨⟨.flag, h⟩, lane_apart (q := .flag) (by decide) h⟩
  | dead =>
    refine (dead_turn sole_same sole_late deads0 (by native_decide) h0 (adds_mem sole_adds h0.mem s) t g).mono fun c' ⟨h', _, t', l', e, u⟩ => ?_
    have e {l : List UInt16} (hl : (l.all fun a => dead0.contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha => e a (mem_of hl ha)
    exact ⟨⟨h', t', l'.1, e (by native_decide), e (by native_decide), sz.same (e (by native_decide)), (HoldTo.start G).keep (kind_cells hh) (kind_cells down_kind) u, .none l'.2⟩, e (by native_decide), e (by native_decide)⟩
  | live =>
    refine (goomba_turn (k := 0) (by decide) (by simp) turns0 floors0 (by simp) (by decide) h0 t (fun _ h => by cases h) (f.floored s) g sz hh G).mono fun c' ⟨h', t', _, l', e, v, H, w⟩ => ?_
    have e {l : List UInt16} (hl : (l.all fun a => mates0.contains a && allHeld.held.contains a) = true) : ∀ a ∈ l, c'.p.ram a = c.p.ram a := fun a ha => by
      have := List.all_eq_true.1 hl a ha
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
      exact e a this.1 this.2
    exact ⟨⟨h', t', l', e (by native_decide), v, sz.same (e (by native_decide)), H, w⟩, e (by native_decide), e (by native_decide)⟩

/-- **Slot 1's turn.** Slot 0's goomba may be turned round. -/
theorem turn1 (h0 : Here 0xAF05 0xF9 (.set [(1 : Foe).x]) c) (t : Has (turnC 1 ++ modeC) c.p.ram) (l : Lane 1 c.p.ram) (f : Floored 1 c.p.ram) (o : Lane 0 c.p.ram)
    (sz : Sized c.p.ram) (hh : h ∈ kinds) (G : Has h c.p.ram) :
    Thru late.spec V c fun c' => Turned h 1 c.p.ram c' ∧ Lane 0 c'.p.ram ∧ (Within 0 c.p.ram → Within 0 c'.p.ram) := by
  have cl (k : Foe) (q : Cls) (n : q ≠ .live) : ∀ d ∈ laneC k q, d.1 ∈ [k.on, k.kind, k.state] := by
    intro d hd
    cases q <;> simp only [laneC, offFoe, flagC, deadFoe, List.mem_cons, List.not_mem_nil, or_false, ne_eq, not_true_eq_false] at hd n
    · subst hd; simp
    · rcases hd with rfl | rfl <;> simp
    · rcases hd with rfl | rfl | rfl <;> simp
  have idle {q : Cells} (hq : q ∈ [offFoe 1, flagC 1]) (g : Has q c.p.ram) (u : ∀ r, Has q r → Lane 1 r ∧ ¬ Has (rowOn 1 rowHeight) r) :
      Thru late.spec V c fun c' => Turned h 1 c.p.ram c' ∧ Lane 0 c'.p.ram ∧ (Within 0 c.p.ram → Within 0 c'.p.ram) :=
    (idle_turn (w := []) idles1 (by native_decide) h0 (by simpa using t) hq g).mono fun c' ⟨h', t', g', e⟩ =>
      ⟨⟨h', by simpa using t', (u _ g').1, fun a ha => e a (mem_of (by native_decide) ha), fun a ha => e a (mem_of (by native_decide) ha), sz.same fun a ha => e a (mem_of (by native_decide) ha),
        (HoldTo.start G).keep (kind_cells hh) (kind_cells down_kind) fun a ha => e a (List.mem_append_left _ ha), .none (u _ g').2⟩, o.same fun a ha => e a (mem_of (by native_decide) ha), fun w => w.keep fun a ha => e a (mem_of (by native_decide) ha)⟩
  obtain ⟨q, g⟩ := l
  cases q with
  | off => exact idle (q := offFoe _) (by simp) g fun _ h => ⟨⟨.off, h⟩, lane_apart (q := .off) (by decide) h⟩
  | flag => exact idle (q := flagC _) (by simp) g fun _ h => ⟨⟨.flag, h⟩, lane_apart (q := .flag) (by decide) h⟩
  | dead =>
    exact (dead_turn (A := late) rfl (by native_decide) deads1 (by native_decide) h0 h0.mem t g).mono fun c' ⟨h', _, t', l', e, u⟩ =>
      ⟨⟨h', t', l'.1, fun a ha => e a (mem_of (by native_decide) ha), fun a ha => e a (mem_of (by native_decide) ha), sz.same fun a ha => e a (mem_of (by native_decide) ha), (HoldTo.start G).keep (kind_cells hh) (kind_cells down_kind) u, .none l'.2⟩,
        o.same fun a ha => e a (mem_of (by native_decide) ha), fun w => w.keep fun a ha => (List.mem_append.1 ha).elim (fun ha => e a (mem_of (by native_decide) ha)) fun ha => u a (edge_still a ha)⟩
  | live =>
    have lk : ∀ a ∈ looks, a ∈ mates1 ∧ a ∈ allHeld.held := by decide
    have szs : ∀ a ∈ sizes, a ∈ mates1 ∧ a ∈ allHeld.held := by decide
    have hold : ∀ a ∈ [Foe.on 0, Foe.kind 0, Foe.state 0], a ∈ mates1 ∧ a ∈ allHeld.held := by decide
    have pls : ∀ a ∈ [Foe.page 0, Foe.pixel 0], a ∈ mates1 ∧ a ∈ allHeld.held := by decide
    obtain ⟨q, w⟩ := o
    by_cases n : q = .live
    · subst n
      have p : Has pace0 c.p.ram := fun d hd => by rw [List.mem_singleton.1 hd]; exact w (Foe.speed 0, .set [8, 0xF8]) (by simp [laneC, rowOn])
      refine (goomba_turn (k := 1) (by decide) (by simp) turns1 floors1 (by decide) (by decide) h0 t p f g sz hh G).mono fun c' ⟨h', t', p', l', e, s, H, y⟩ =>
        ⟨⟨h', t', l', fun a ha => e a (lk a ha).1 (lk a ha).2, s, sz.same fun a ha => e a (szs a ha).1 (szs a ha).2, H, y⟩,
        ⟨.live, fun d hd => ?_⟩, fun v => v.same (fun _ => w) (e _ (pls _ (by simp)).1 (pls _ (by simp)).2) (e _ (pls _ (by simp)).1 (pls _ (by simp)).2) fun a ha => H.same a (edge_his a ha)⟩
      have e {a : UInt16} (ha : a ∈ [Foe.on 0, Foe.kind 0, Foe.state 0, Foe.top 0, Foe.sheet 0]) : c'.p.ram a = c.p.ram a :=
        e a (mem_of (by native_decide) ha) (mem_of (by native_decide) ha)
      have wd := w d hd
      simp only [laneC, rowOn, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [e (by simp)]; exact wd
      · rw [e (by simp)]; exact wd
      · rw [e (by simp)]; exact wd
      · exact p' _ (List.mem_singleton.2 rfl)
      · rw [e (by simp)]; exact wd
      · rw [e (by simp)]; exact wd
    · exact (goomba_turn (k := 1) (by decide) (by simp) turns2 floors2 (by simp) (by decide) h0 t (fun _ h => by cases h) f g sz hh G).mono fun c' ⟨h', t', _, l', e, s, H, y⟩ =>
        have w' : Has (laneC 0 q) c'.p.ram := w.same fun d hd => have m := hold _ (cl 0 q n d hd); e _ m.1 m.2
        ⟨⟨h', t', l', fun a ha => e a (lk a ha).1 (lk a ha).2, s, sz.same fun a ha => e a (szs a ha).1 (szs a ha).2, H, y⟩, ⟨q, w'⟩, fun _ => .none (lane_apart n w')⟩

#print axioms turn0
#print axioms turn1
end Smb.Level.Surface.Lanes
