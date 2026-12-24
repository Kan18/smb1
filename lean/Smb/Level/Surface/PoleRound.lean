import Smb.Level.Surface.PoleHeights
import Smb.Level.Play.Paced
import Smb.Exec.PoleRightOk

/-!
# No low grab off the floor, on either side of the pole

`no_low_grab_steps` leaves out pixels 3176 and 3177. With the routine's own speeds (`Smb.Exec.PoleRight`) these are out of reach as well: `no_low_grab_round`.
A frame is `Walks`: `Steps`, and in his routine `$74E` ≠ 0 (no water) and `$0C` at most 3.
-/
namespace Smb.Level.Surface.Round
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleRight Smb.Level.Play
open Smb.Exec.PoleBase (Mode Way sv base push risesOn beside dir speedOkB bools speeds places)
open Smb.Bound.Opening33 (X stepX stopped)

/-- **His routine** on land. -/
inductive Treads (c : Foot) : X → Int → AirS → Prop
  | ground {y : X} {sb timer coll area : UInt8} : area ≠ 0 → c.st = 0 → y = stepX c.x 0 (lrOf sb) area (sb &&& 0xC0) timer 8 sb coll →
      Treads c y (c.p + 16 * sv y.v) c.air
  | jump {y : X} {st lr ab timer sb coll area : UInt8} : area ≠ 0 → lr ≤ 3 → c.st = 0 → st ≠ 0 → 0x500 ≤ c.air.p →
      y = stepX c.x st lr area ab timer 8 sb coll → Treads c y (c.p + 16 * sv y.v) (airMove (leap c.air.p c.x.xa) false)
  | flight {y : X} {b : AirS} {st lr ab timer sb coll area : UInt8} : area ≠ 0 → lr ≤ 3 → c.st ≠ 0 → st ≠ 0 → airHigh c.air = true →
      (c.air.w < 0x8000 → c.air.w < 0x7000) → y = stepX c.x st lr area ab timer 8 sb coll → b ∈ airWays c.air → Treads c y (c.p + 16 * sv y.v) b

theorem Treads.moved {c : Foot} {y : X} {m : Int} {b : AirS} (h : Treads c y m b) : Moved c y m b := by
  cases h with
  | ground _ s e => exact .ground s e
  | jump _ _ s n p e => exact .jump s n p e
  | flight _ _ s n hi w e b => exact .flight s n hi w e b

/-- **One frame.** -/
inductive Walks (c c' : Foot) : Prop
  | idle : c'.p = c.p → c'.st = c.st → c'.air = c.air → (c'.x = { c.x with v := c'.x.v } ∨ c'.x = stopped c.x c'.x.v) → (c'.x.v = c.x.v ∨ c'.x.v = 0) → Walks c c'
  | step {y : X} {m : Int} {b : AirS} : Treads c y m b → Lands y m b c' → Falls c b c' → Topped c' → Walks c c'

theorem Walks.steps {c c' : Foot} (h : Walks c c') : Steps c c' := by
  cases h with
  | idle a b d e f => exact .idle a b d e f
  | step t l f p => exact .step t.moved l f p

/-! ## The speeds are the table's -/

@[irreducible] def tb : Tab × Tab := tabs ()
@[irreducible] def hs : ByteArray := met tb

theorem checks : tableOk tb = true ∧ (∀ s ∈ seeds, inSet hs s = true) ∧ closed tb hs = true := by
  have k : (tableOk tb && seeds.all (inSet hs) && closed tb hs) = true := by unfold hs tb; exact right_ok
  simp only [Bool.and_eq_true, List.all_eq_true] at k
  exact ⟨k.1.1, k.1.2, k.2⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem fill_ground (x : LX) (lr ab timer sb coll : UInt8) :
    ∃ z ∈ fill (cells x), cells (stepL z 0 lr 1 ab timer 8 sb coll) = cells (stepL x 0 lr 1 ab timer 8 sb coll) := by
  have key : ∃ f : UInt8, (f = 0 ∨ f = 0xFF) ∧
      cells (stepL { cells x with f := f, rs := if x.rs = 0 then 0 else 1 } 0 lr 1 ab timer 8 sb coll) = cells (stepL x 0 lr 1 ab timer 8 sb coll) := by
    by_cases h : cells (stepL { cells x with f := 0, rs := if x.rs = 0 then 0 else 1 } 0 lr 1 ab timer 8 sb coll) = cells (stepL x 0 lr 1 ab timer 8 sb coll)
    · exact ⟨0, .inl rfl, h⟩
    · refine ⟨0xFF, .inr rfl, ?_⟩
      obtain ⟨v, f, face, md, xa, rs⟩ := x
      simp only [cells, rep, stepL, xPhysics, animSpeed, imposeFriction, tbl3, LX.mk.injEq] at h ⊢
      bv_decide
  obtain ⟨f, hf, e⟩ := key
  refine ⟨_, ?_, e⟩
  unfold fill
  rcases hf with rfl | rfl <;> by_cases r : x.rs = 0 <;> simp [r]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem fill_air (x : LX) (lr coll : UInt8) :
    ∃ z ∈ fill (cells x), cells (stepL z 1 lr 1 0 0 8 0 coll) = cells (stepL x 1 lr 1 0 0 8 0 coll) := by
  have key : ∃ f : UInt8, (f = 0 ∨ f = 0xFF) ∧
      cells (stepL { cells x with f := f, rs := if x.rs = 0 then 0 else 1 } 1 lr 1 0 0 8 0 coll) = cells (stepL x 1 lr 1 0 0 8 0 coll) := by
    by_cases h : cells (stepL { cells x with f := 0, rs := if x.rs = 0 then 0 else 1 } 1 lr 1 0 0 8 0 coll) = cells (stepL x 1 lr 1 0 0 8 0 coll)
    · exact ⟨0, .inl rfl, h⟩
    · refine ⟨0xFF, .inr rfl, ?_⟩
      obtain ⟨v, f, face, md, xa, rs⟩ := x
      simp only [cells, rep, stepL, xPhysics, animSpeed, imposeFriction, tbl3, LX.mk.injEq] at h ⊢
      bv_decide
  obtain ⟨f, hf, e⟩ := key
  refine ⟨_, ?_, e⟩
  unfold fill
  rcases hf with rfl | rfl <;> by_cases r : x.rs = 0 <;> simp [r]

theorem ground_fine {x a : LX} (h : a ∈ groundAny x) : cells a ∈ fineGround (cells x) := by
  unfold groundAny at h
  obtain ⟨sb, h1, h⟩ := List.mem_flatMap.1 h
  obtain ⟨t, h2, h⟩ := List.mem_flatMap.1 h
  obtain ⟨c, h3, rfl⟩ := List.mem_map.1 h
  obtain ⟨z, hz, e⟩ := fill_ground x (lrOf sb) (sb &&& 0xC0) t sb c
  exact List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨sb, h1, List.mem_flatMap.2 ⟨t, h2, List.mem_map.2 ⟨c, h3, rfl⟩⟩⟩, e⟩⟩

theorem air_fine {x a : LX} (h : a ∈ airAny x) : cells a ∈ fineAir (cells x) := by
  unfold airAny at h
  obtain ⟨lr, h1, h⟩ := List.mem_flatMap.1 h
  obtain ⟨c, h3, rfl⟩ := List.mem_map.1 h
  obtain ⟨z, hz, e⟩ := fill_air x lr c
  exact List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨lr, h1, List.mem_map.2 ⟨c, h3, rfl⟩⟩, e⟩⟩

/-- The speed cells between frames: `$33` and `$45` at most 3, and `$45` follows the speed. -/
structure Sane (x : X) : Prop where
  speed : speedOkB x.v = true
  face : x.face ≤ 3
  md : x.md ≤ 3
  sign : signed x.v x.md = true

theorem dirNo_mem {a : UInt8} (h : a ≤ 3) : a ∈ dirNos := by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by bv_decide
  rcases this with rfl | rfl | rfl | rfl <;> decide
theorem rep_mem (a : UInt8) : rep a ∈ reps := by
  unfold rep; repeat' split
  all_goals decide

theorem Sane.key {x : X} (h : Sane x) : cells (ofX x) ∈ keys :=
  List.mem_flatMap.2 ⟨x.v, speed_mem h.speed, List.mem_flatMap.2 ⟨x.face, dirNo_mem h.face, List.mem_flatMap.2 ⟨x.md,
    List.mem_filter.2 ⟨dirNo_mem h.md, h.sign⟩, List.mem_map.2 ⟨_, rep_mem x.xa, rfl⟩⟩⟩⟩

theorem Sane.zero {x : X} (h : Sane x) : Sane { x with v := 0 } := ⟨show speedOkB 0 = true by decide, h.face, h.md, rfl⟩
theorem stopped_sane {y : X} {w : UInt8} (ok : speedOkB y.v = true) (f : y.face ≤ 3) (m : y.md ≤ 3) (hw : w = y.v ∨ w = 0) : Sane (stopped y w) := by
  refine ⟨show speedOkB w = true by rcases hw with rfl | rfl; exact ok; decide, f, ?_, ?_⟩ <;>
  · obtain ⟨v, _, _, md, _, _⟩ := y
    simp only [stopped, signed, bne] at *
    rcases hw with rfl | rfl <;> bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem step_small (x : X) (st lr area ab timer sb coll : UInt8) (l : lr ≤ 3) (f : x.face ≤ 3) (m : x.md ≤ 3) :
    (stepX x st lr area ab timer 8 sb coll).face ≤ 3 ∧ (stepX x st lr area ab timer 8 sb coll).md ≤ 3 := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  constructor <;> simp only [stepX, xPhysics, animSpeed, imposeFriction, tbl3] at * <;> bv_decide

/-- What a run of the routine gives. -/
structure Ran (y : X) : Prop where
  speed : speedOkB y.v = true
  face : y.face ≤ 3
  md : y.md ≤ 3

theorem tab_mem {k : LX} (h : k ∈ keys) : (∀ a ∈ fineGround k, a ∈ tb.1[keyNo k]!) ∧ ∀ a ∈ fineAir k, a ∈ tb.2[keyNo k]! := by
  have := List.all_eq_true.1 checks.1 k h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
  exact this

theorem ground_tab {x y : X} (h : Sane x) {sb area timer coll : UInt8} (a : area ≠ 0) (hy : y = stepX x 0 (lrOf sb) area (sb &&& 0xC0) timer 8 sb coll) :
    cells (ofX y) ∈ tb.1[keyNo (cells (ofX x))]! ∧ Ran y := by
  have s := step_small x 0 (lrOf sb) area (sb &&& 0xC0) timer sb coll (lrOf_le sb) h.face h.md
  refine ⟨(tab_mem h.key).1 _ (ground_fine (by rw [hy]; exact ground_any_mem a)), ?_, by rw [hy]; exact s.1, by rw [hy]; exact s.2⟩
  exact (ground_mem (c := ⟨x, 0, 0, default⟩) (t := .floor) h.speed hy).2

theorem air_tab {x y : X} (h : Sane x) {st lr ab sb area timer coll : UInt8} (a : area ≠ 0) (l : lr ≤ 3) (n : st ≠ 0)
    (hy : y = stepX x st lr area ab timer 8 sb coll) : cells (ofX y) ∈ tb.2[keyNo (cells (ofX x))]! ∧ Ran y := by
  have s := step_small x st lr area ab timer sb coll l h.face h.md
  refine ⟨(tab_mem h.key).2 _ (air_fine (by rw [hy]; exact air_any_mem n l a)), ?_, by rw [hy]; exact s.1, by rw [hy]; exact s.2⟩
  exact (air_mem (c := ⟨x, 0, 0, default⟩) (t := .floor) h.speed n hy).2

/-! ## A frame is one of the check's -/

def seen (c : Foot) (t : Mode) : RS := ⟨c.p / 16, cells (ofX c.x), t⟩
def Good (s : RS) : Prop := loose s = true ∨ inSet hs s = true

/-- **What holds between frames**: `Surface.Inv`, with the finer states. -/
def Inv (c : Foot) : Prop := Sane c.x ∧ (c.air.p < 0xA500 ∨ ∃ t, Is c t ∧ Good (seen c t))

theorem rep_fast (a : UInt8) : (25 ≤ rep a) = (25 ≤ a) := by unfold rep; apply propext; constructor <;> intro h <;> bv_decide

theorem beside_loose {s : RS} (h : beside s.q = true) (m : s.mode = .floor ∨ s.mode = .falls) : loose s = true := by
  unfold loose; rcases m with m | m <;> rw [m] <;> exact h

theorem falls_ways {s : RS} (m : s.mode = .falls) {p : LX} (h : p ∈ tb.2[keyNo s.x]!) {b : AirS} (bw : b.w < 0x8000) :
    ∃ w, (p, w) ∈ ways tb s ∧ Fits w b := by
  have mem : ∀ x, x ∈ [(p, (⟨true, true, false, .falls⟩ : Way)), (p, ⟨false, true, false, .falls⟩), (p, ⟨true, false, false, .floor⟩)] → x ∈ ways tb s := by
    intro x hx; unfold ways; rw [m]; exact List.mem_flatMap.2 ⟨p, h, hx⟩
  rcases u16_split b.p 0xB000 with h | h
  · rcases u16_split b.p 0xA800 with k | k
    · exact ⟨⟨false, true, false, .falls⟩, mem _ (by simp), (decide_eq_false fun x => u16_absurd k x).symm, (decide_eq_true h).symm, (not_up bw).symm, h, bw⟩
    · exact ⟨⟨true, true, false, .falls⟩, mem _ (by simp), (decide_eq_true k).symm, (decide_eq_true h).symm, (not_up bw).symm, h, bw⟩
  · exact ⟨⟨true, false, false, .floor⟩, mem _ (by simp), (decide_eq_true (u16_a8 h).1).symm, (decide_eq_false fun x => u16_absurd x h).symm, (not_up bw).symm, h, bw⟩

theorem treads_ran {c : Foot} (ok : Sane c.x) {y : X} {m : Int} {b : AirS} (h : Treads c y m b) : Ran y ∧ m = c.p + 16 * sv y.v := by
  cases h with
  | ground a _ hy => exact ⟨(ground_tab ok a hy).2, rfl⟩
  | jump a l _ n _ hy => exact ⟨(air_tab ok a l n hy).2, rfl⟩
  | flight a l _ n _ _ hy _ => exact ⟨(air_tab ok a l n hy).2, rfl⟩

/-- **His routine is one of the ways**, if it leaves him at `$A5` or more. -/
theorem treads_way {c : Foot} (inv : Inv c) {y : X} {m : Int} {b : AirS} (h : Treads c y m b)
    (side : c.air.p < 0xA500 → 0xA500 ≤ b.p → beside (c.p / 16) = true) (low : 0xA500 ≤ b.p) :
    ∃ t w, Good (seen c t) ∧ (cells (ofX y), w) ∈ ways tb (seen c t) ∧ Fits w b := by
  obtain ⟨ok, inv⟩ := inv
  obtain ⟨⟨h1, h2, h3⟩, H2, H3⟩ := heights
  cases h with
  | @ground sb timer coll area a0 s0 hy =>
    rcases inv with hi | ⟨t, is, good⟩
    · exact (u16_absurd hi low).elim
    · have t0 : t = .floor := by cases t <;> first | rfl | exact absurd s0 is.1
      subst t0
      refine ⟨.floor, ⟨true, false, false, .floor⟩, good, List.mem_append_left _ (List.mem_map.2 ⟨_, (ground_tab ok a0 hy).1, rfl⟩), ?_⟩
      exact ⟨(decide_eq_true (u16_a8 is.2.1).1).symm, (decide_eq_false fun x => u16_absurd x is.2.1).symm, (not_up is.2.2.2).symm, is.2.1, is.2.2.2⟩
  | @jump st lr ab timer sb coll area a0 l0 s0 s5 p5 hy =>
    rcases inv with hi | ⟨t, is, good⟩
    · exact (u16_absurd (leap_up p5 hi _) low).elim
    · have t0 : t = .floor := by cases t <;> first | rfl | exact absurd s0 is.1
      subst t0
      have l := leap_floor is.2.1 is.2.2.1 c.x.xa
      refine ⟨.floor, ⟨true, true, true, if 25 ≤ (seen c .floor).x.xa then .f1 else .s1⟩, good,
        List.mem_append_right _ (List.mem_map.2 ⟨_, (air_tab ok a0 l0 s5 hy).1, rfl⟩), ?_⟩
      have e : (25 ≤ (seen c .floor).x.xa) = (25 ≤ c.x.xa) := rep_fast c.x.xa
      by_cases q : 25 ≤ c.x.xa
      · rw [ite_eq_left q] at l
        rw [ite_eq_left (e ▸ q : 25 ≤ (seen c .floor).x.xa), l]
        exact ⟨(decide_eq_true h1).symm, (decide_eq_true h2).symm, (decide_eq_true h3).symm, rfl⟩
      · rw [ite_eq_right q] at l
        rw [ite_eq_right (fun z => q (e ▸ z) : ¬ 25 ≤ (seen c .floor).x.xa)]
        have u := (H3 _ l).1
        exact ⟨(decide_eq_true u.1).symm, (decide_eq_true u.2.1).symm, (decide_eq_true u.2.2).symm, l⟩
  | @flight b st lr ab timer sb coll area a0 l0 s0 s5 hi slow hy hb =>
    have down (w : c.air.w < 0x8000) := down_way hb hi (slow w)
    have k := (air_tab ok a0 l0 s5 hy).1
    have go (good : Good (seen c .falls)) (w : c.air.w < 0x8000) : ∃ t w, Good (seen c t) ∧ (cells (ofX y), w) ∈ ways tb (seen c t) ∧ Fits w b := by
      obtain ⟨w', a1, a2⟩ := falls_ways (s := seen c .falls) rfl k (down w).2
      exact ⟨.falls, w', good, a1, a2⟩
    rcases inv with h | ⟨t, is, good⟩
    · by_cases w : c.air.w < 0x8000
      · exact go (.inl (beside_loose (side h low) (.inr rfl))) w
      · exact (u16_absurd (u16_le_lt (up_way hb hi w) h) low).elim
    · cases t with
      | floor => exact absurd is.1 s0
      | falls => exact go good is.2.2.2
      | f1 =>
        rw [is.2] at hb
        have u := H2 b hb
        exact ⟨.f1, ⟨false, true, true, .f2⟩, good, List.mem_map.2 ⟨_, k, rfl⟩, (decide_eq_false fun x => u16_absurd u.2.1 x).symm,
          (decide_eq_true (u16_b0 u.2.1)).symm, (decide_eq_true u.2.2.1).symm, hb⟩
      | s1 =>
        have u := (H3 _ is.2).2 b hb
        exact ⟨.s1, ⟨true, true, true, .s2⟩, good, List.mem_map.2 ⟨_, k, rfl⟩, (decide_eq_true u.1).symm,
          (decide_eq_true u.2.1).symm, (decide_eq_true u.2.2.1).symm, _, is.2, hb⟩
      | f2 => exact (u16_absurd ((H2 _ is.2).2.2.2 b hb) low).elim
      | s2 =>
        obtain ⟨a, ha, h2⟩ := is.2
        exact (u16_absurd (((H3 a ha).2 _ h2).2.2.2 b hb) low).elim

/-! ## The closed set -/

theorem in_range {s : RS} (h : inSet hs s = true) : 3146 * 16 ≤ s.q ∧ s.q < 3191 * 16 := by
  unfold inSet at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem met_facts {s : RS} (h : inSet hs s = true) (k : s.x ∈ keys) : low tb s = false ∧ ∀ t ∈ succ tb s, Good t := by
  have r := in_range h
  have c := checks.2.2
  unfold closed at c
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 c s.q (List.mem_map.2 ⟨(s.q - 3146 * 16).toNat, List.mem_range.2 (by omega), by omega⟩)) s.x k) s.mode
    (by cases s.mode <;> decide)
  have e : (⟨s.q, s.x, s.mode⟩ : RS) = s := rfl
  simp only [e, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true] at this
  exact this

theorem seed_met {s : RS} (a : 3146 * 16 ≤ s.q) (b : s.q < 3191 * 16) (c : beside s.q = true) (k : s.x ∈ keys) (m : s.mode = .floor ∨ s.mode = .falls) :
    inSet hs s = true := by
  refine checks.2.1 s ?_
  obtain ⟨q, x, md⟩ := s
  refine List.mem_flatMap.2 ⟨q, List.mem_filter.2 ⟨List.mem_map.2 ⟨(q - 3146 * 16).toNat, List.mem_range.2 (by simp only at a b; omega), by simp only at a; omega⟩, c⟩,
    List.mem_flatMap.2 ⟨x, k, ?_⟩⟩
  rcases m with m | m <;> (simp only at m; subst m; simp)

theorem good_cases {s : RS} (g : Good s) (k : s.x ∈ keys) :
    inSet hs s = true ∨ s.mode = .f2 ∨ s.mode = .s2 ∨ ((s.mode = .floor ∨ s.mode = .falls) ∧ (s.q < 3146 * 16 ∨ 3191 * 16 ≤ s.q)) ∨
      ((s.mode = .f1 ∨ s.mode = .s1) ∧ (s.q < 3150 * 16 ∨ 3187 * 16 ≤ s.q)) := by
  rcases g with g | g
  · unfold loose at g
    cases hm : s.mode <;> rw [hm] at g
    case f2 => exact .inr (.inl rfl)
    case s2 => exact .inr (.inr (.inl rfl))
    case f1 => exact .inr (.inr (.inr (.inr ⟨.inl rfl, by simpa using g⟩)))
    case s1 => exact .inr (.inr (.inr (.inr ⟨.inr rfl, by simpa using g⟩)))
    all_goals
      by_cases a : 3146 * 16 ≤ s.q
      · by_cases b : s.q < 3191 * 16
        · exact .inl (seed_met a b g k (by rw [hm]; simp))
        · exact .inr (.inr (.inr (.inl ⟨by simp, .inr (by omega)⟩)))
      · exact .inr (.inr (.inr (.inl ⟨by simp, .inl (by omega)⟩)))
  · exact .inl g

theorem far_loose {s : RS} (h : s.q < 3150 * 16 ∨ 3187 * 16 ≤ s.q) : loose s = true := by
  unfold loose beside
  cases s.mode <;> simp only [Bool.or_eq_true, decide_eq_true_eq] <;> omega

theorem loose_same {s t : RS} (q : t.q = s.q) (m : t.mode = s.mode) (h : loose s = true) : loose t = true := by
  unfold loose at *; rw [q, m]; exact h

/-- A frame without his routine. -/
theorem inv_idle {c c' : Foot} (inv : Inv c) (hp : c'.p = c.p) (hs' : c'.st = c.st) (ha : c'.air = c.air)
    (hx : c'.x = { c.x with v := c'.x.v } ∨ c'.x = stopped c.x c'.x.v) (hv : c'.x.v = c.x.v ∨ c'.x.v = 0) : Inv c' := by
  obtain ⟨ok, inv⟩ := inv
  have ok' : Sane c'.x := by
    rcases hx with hx | hx
    · rcases hv with h | h
      · rw [hx, h]; exact ok
      · rw [hx, h]; exact ok.zero
    · rw [hx]; exact stopped_sane ok.speed ok.face ok.md hv
  refine ⟨ok', ?_⟩
  rcases inv with h | ⟨t, is, good⟩
  · left; rw [ha]; exact h
  refine .inr ⟨t, is_same hs' ha is, ?_⟩
  rcases good with g | g
  · exact .inl (loose_same (s := seen c t) (by show c'.p / 16 = c.p / 16; rw [hp]) rfl g)
  have go := (met_facts g ok.key).2
  have e : seen c' t = seen c t ∨ seen c' t ∈ Smb.Exec.PoleRight.succ tb (seen c t) := by
    unfold Smb.Exec.PoleRight.succ
    rcases hx with hx | hx
    · rcases hv with h | h
      · left; unfold seen; rw [hp, hx, h]
      · right
        have : seen c' t = { seen c t with x := { (seen c t).x with v := 0 } } := by unfold seen; rw [hp, hx, h]; rfl
        rw [this]; exact List.mem_cons_self
    · right
      rcases hv with h | h
      · have : seen c' t = { seen c t with x := stoppedL (seen c t).x (seen c t).x.v } := by unfold seen; rw [hp, hx, h]; rfl
        rw [this]; exact .tail _ (.tail _ (.head _))
      · have : seen c' t = { seen c t with x := stoppedL (seen c t).x 0 } := by unfold seen; rw [hp, hx, h]; rfl
        rw [this]; exact .tail _ (.head _)
  rcases e with e | e
  · rw [e]; exact .inr g
  · exact go _ e

/-- **The invariant goes through a frame.** -/
theorem Inv.step {c c' : Foot} (inv : Inv c) {y : X} {m : Int} {b : AirS} (mv : Treads c y m b)
    (side : c.air.p < 0xA500 → 0xA500 ≤ b.p → beside (c.p / 16) = true) (l : Lands y m b c') : Inv c' := by
  obtain ⟨ran, em⟩ := treads_ran inv.1 mv
  rcases u16_split b.p 0xA500 with hb | low5
  · have k := l.high hb
    exact ⟨by rw [l.speeds]; exact stopped_sane ran.speed ran.face ran.md k.2, .inl k.1⟩
  obtain ⟨t0, w, good, mem, fits⟩ := treads_way inv mv side low5
  obtain ⟨t, is, tt, tn⟩ := lands_is l fits low5
  obtain ⟨d1, d2, dv⟩ := l.far low5
  refine ⟨by rw [l.speeds]; exact stopped_sane ran.speed ran.face ran.md dv, .inr ⟨t, is, ?_⟩⟩
  have vs := sv_small ran.speed
  have q' : (seen c' t).q = c'.p / 16 := rfl
  have q0 : (seen c t0).q = c.p / 16 := rfl
  rcases good_cases good inv.1.key with g | g | g | ⟨_, g⟩ | ⟨g0, g⟩
  · obtain ⟨_, go⟩ := met_facts g inv.1.key
    obtain ⟨a1, a2⟩ := in_range g
    rw [q0] at a1 a2
    have n1 : 3136 ≤ m / 256 := by omega
    have n2 : m / 256 < 3200 := by omega
    have pl := l.near low5 n1 n2
    rw [← fits.1, ← fits.2.1, ← fits.2.2.1] at pl
    have eq : (c.p / 16 + sv y.v) = m / 16 := by omega
    have et := tn n1 n2
    refine go _ ?_
    unfold Smb.Exec.PoleRight.succ
    refine .tail _ (.tail _ (.tail _ (List.mem_flatMap.2 ⟨_, mem, ?_⟩)))
    generalize ho : base (m / 256) w.low w.feet w.up y.v (rightOf y) = o at pl
    obtain ⟨pp, pv⟩ := pl
    have key (stop : Bool) (hs : c'.x.v = if o.2 || stop then 0 else y.v) : after (seen c t0) (cells (ofX y), w) stop = seen c' t := by
      have e1 : (seen c t0).q + sv (cells (ofX y)).v = m / 16 := eq
      have e2 : m / 16 / 16 = m / 256 := by omega
      have e3 : c'.p / 16 = m / 16 + 16 * o.1 := by omega
      unfold after
      simp only [e1, e2]
      show (⟨m / 16 + 16 * (base (m / 256) w.low w.feet w.up y.v (rightOf y)).1,
        stoppedL (cells (ofX y)) (if (base (m / 256) w.low w.feet w.up y.v (rightOf y)).2 || stop then 0 else y.v),
        if w.up && !risesOn (m / 256) true then .falls else w.to⟩ : RS) = _
      rw [ho, ← hs, ← et, ← e3]
      have k : seen c' t = ⟨c'.p / 16, cells (ofX (stopped y c'.x.v)), t⟩ := by rw [← l.speeds]; rfl
      rw [k]; rfl
    rcases pv with h | h
    · exact List.mem_map.2 ⟨false, by decide, key false (by rw [h, Bool.or_false])⟩
    · exact List.mem_map.2 ⟨true, by decide, key true (by rw [h, Bool.or_true]; rfl)⟩
  · have g : t0 = .f2 := g
    subst g; exact absurd mem (List.not_mem_nil)
  · have g : t0 = .s2 := g
    subst g; exact absurd mem (List.not_mem_nil)
  · exact .inl (far_loose (by rw [q0] at g; rw [q']; omega))
  · have hw : w.to = .f2 ∨ w.to = .s2 := by
      rcases g0 with g0 | g0
      · have g0 : t0 = .f1 := g0
        subst g0
        obtain ⟨_, _, e⟩ := List.mem_map.1 mem
        exact .inl (by rw [← (Prod.mk.inj e).2])
      · have g0 : t0 = .s1 := g0
        subst g0
        obtain ⟨_, _, e⟩ := List.mem_map.1 mem
        exact .inr (by rw [← (Prod.mk.inj e).2])
    left
    rcases tt with tt | ⟨tt, _⟩
    · rcases hw with h | h <;> (rw [tt, h]; rfl)
    · rw [tt]
      refine beside_loose ?_ (.inr rfl)
      show beside (c'.p / 16) = true
      rw [q0] at g
      unfold beside
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega

/-- What `low_grab` says of a grab at `$A5` or more: rising, at one of dirNos pixels. -/
structure LowGrab (m : Int) (b : AirS) : Prop where
  height : 0xA500 ≤ b.p ∧ b.p < 0xA800
  up : 0x8000 ≤ b.w
  place : m / 256 = 3158 ∨ m / 256 = 3159 ∨ m / 256 = 3176 ∨ m / 256 = 3177

theorem Inv.no_grab {c : Foot} (inv : Inv c) {y : X} {m : Int} {b : AirS} (mv : Treads c y m b)
    (side : c.air.p < 0xA500 → 0xA500 ≤ b.p → beside (c.p / 16) = true) : ¬ LowGrab m b := by
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  obtain ⟨ran, em⟩ := treads_ran inv.1 mv
  obtain ⟨t0, w, good, mem, f1', _, f3', f4'⟩ := treads_way inv mv side h1
  have wl : w.low = false := f1'.trans (decide_eq_false fun x => u16_absurd h2 x)
  have wu : w.up = true := f3'.trans (decide_eq_true h3)
  have vs := sv_small ran.speed
  have q0 : (seen c t0).q = c.p / 16 := rfl
  -- only the second frame of a fast jump
  have t1 : t0 = .f1 ∧ cells (ofX y) ∈ tb.2[keyNo (seen c t0).x]! := by
    cases t0 with
    | f1 => obtain ⟨p, hp, e⟩ := List.mem_map.1 mem; exact ⟨rfl, by rw [← (Prod.mk.inj e).1]; exact hp⟩
    | f2 => exact absurd mem List.not_mem_nil
    | s2 => exact absurd mem List.not_mem_nil
    | s1 => obtain ⟨p, hp, e⟩ := List.mem_map.1 mem; rw [← (Prod.mk.inj e).2] at wl; exact absurd wl (by decide)
    | floor =>
      rcases List.mem_append.1 mem with k | k <;>
      · obtain ⟨p, hp, e⟩ := List.mem_map.1 k; rw [← (Prod.mk.inj e).2] at wl; exact absurd wl (by simp)
    | falls =>
      obtain ⟨p, hp, k⟩ := List.mem_flatMap.1 mem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
      rcases k with ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ <;> (rw [k] at wu; exact absurd wu (by decide))
  obtain ⟨rfl, air⟩ := t1
  rcases good_cases good inv.1.key with g | g | g | ⟨g, _⟩ | ⟨_, g⟩
  · have k := (met_facts g inv.1.key).1
    have : low tb (seen c .f1) = true := by
      unfold low
      refine Bool.and_eq_true_iff.2 ⟨rfl, List.any_eq_true.2 ⟨_, air, ?_⟩⟩
      have e : ((seen c .f1).q + sv (cells (ofX y)).v) / 16 = m / 256 := by
        show (c.p / 16 + sv y.v) / 16 = m / 256; omega
      rw [e]; unfold inReach
      rcases h4 with h | h | h | h <;> rw [h] <;> decide
    rw [this] at k; exact absurd k (by decide)
  · exact absurd g (by intro h; cases h)
  · exact absurd g (by intro h; cases h)
  · rcases g with g | g <;> exact absurd g (by intro h; cases h)
  · rw [q0] at g; omega

/-! ## Along a path -/

/-- **Where the paths start**: `Surface.Comes`, with `$33`, `$45` at most 3 and `$45` following the speed. -/
structure Comes (c : Foot) : Prop where
  sane : Sane c.x
  comes : Surface.Comes c

theorem Comes.inv {c : Foot} (a : Comes c) : Inv c := by
  refine ⟨a.sane, a.comes.arrives.place.imp id fun ⟨h, b⟩ => ?_⟩
  rcases h with h | h
  · exact ⟨_, h, .inl (beside_loose b (.inl rfl))⟩
  · exact ⟨_, h, .inl (beside_loose b (.inr rfl))⟩

theorem next {c c' : Foot} (h : Inv c ∧ Level c) (s : Walks c c') : Inv c' ∧ Level c' := by
  refine ⟨?_, (h.2.next s.steps).1⟩
  cases s with
  | idle a b d e f => exact inv_idle h.1 a b d e f
  | step t l _ _ => exact h.1.step t (h.2.moved t.moved).1 l

/-- **On no path does his routine take him to a low grab**, on either side of the pole. -/
theorem no_low_grab_round {w : Nat → Foot} (start : Comes (w 0)) {n : Nat} (path : ∀ i, i < n → Walks (w i) (w (i + 1))) {y : X} {m : Int} {b : AirS}
    (mv : Treads (w n) y m b) : ¬ LowGrab m b := by
  have all : ∀ i, i ≤ n → Inv (w i) ∧ Level (w i) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨start.inv, start.comes.level⟩
    | succ i ih => intro h; exact next (ih (by omega)) (path i (by omega))
  exact (all n (Nat.le_refl n)).1.no_grab mv ((all n (Nat.le_refl n)).2.moved mv.moved).1

#print axioms no_low_grab_round
end Smb.Level.Surface.Round
