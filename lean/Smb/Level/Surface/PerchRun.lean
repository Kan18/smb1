import Smb.Level.Surface.PerchHills
import Smb.Level.Surface.PerchSole
import Smb.Level.Play.PerchFront

/-!
# What the tiles say of a hurt Mario's collision

`tells_run`: from `$B15A` to `$B15D` for `$0E` = `$A`, with the map as `Falling.Soled`, `Falling.Overhead` and `Arcs.HillsBy` have it. `Tells q x`, unless he takes the pole (`$0E` = 4):

* `floor`: with his feet in the floor by 4 pixels at most, and not on his way up, he lands;
* `rise`: on his way up near the floor he does not get the speed that a brick gives (`$FE`);
* `wait`: a jump that has not moved him still has a jump's speed, or he hits something with his head and lands;
* `skip`: above the screen, over the stairs and behind them (`Arcs.Bald`), if the map there is known (`Arcs.HillsBy`), he is in the air behind it, as he was.
-/
namespace Smb.Level.Surface.Perched
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (soles soles24 brows headRows headRows78 restRows soft caught Soled Overhead)
open Smb.Level.Play.Shrink (hurtC homeC doneC pose Poised Touches touchC plainly)

structure Tells (q x : Ram) : Prop where
  floor : q 0xB5 = 1 → 0xB0 ≤ q 0xCE → q 0xCE < 0xB5 → q 0x9F < 0x80 → x 0x0E = 4 ∨ x 0x1D = 0 ∧ x 0xCE = 0xB0
  rise : q 0xB5 = 1 → 0xA2 ≤ q 0xCE → q 0xCE < 0xB0 → 0x80 ≤ q 0x9F → q 0x9F ≠ 0xFE → x 0x0E = 4 ∨ x 0x9F ≠ 0xFE
  wait : q 0xB5 = 1 → q 0x1D = 1 → q 0xCE = 0xB0 → q 0x9F = 0xFB ∨ q 0x9F = 0xFC → x 0x0E = 4 ∨ (x 0x1D = 1 ∧ (x 0x9F = 0xFB ∨ x 0x9F = 0xFC)) ∨ (x 0x1D = 0 ∧ x 0xCE = 0xB0 ∧ x 0x9F = 0)
  skip : q 0xB5 = 0 ∨ q 0xB5 = 1 ∧ Arcs.Bald q ∧ Arcs.HillsBy 19712 q → Floats q x

/-! ## The map as cells -/

private theorem two {g h : VS} {p : UInt8 → Bool} {r : Ram} (a : g.mem (r 0x6D) = true) (b : p (r 0x86) = true) (_ : h = bytes p) : Has (at_ g p) r := by
  intro d hd
  simp only [at_, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact a
  · exact mem_bytes.2 b
private theorem odd_of {u : UInt8} (h : ¬ u &&& 1 = 0) : (u &&& 1 == 1) = true := by simp only [beq_iff_eq]; bv_decide

theorem floor_has {r : Ram} {k : Fin 6} {l : List UInt16} {p : Cells} (e : floors[k.val] = (l, p)) (h : ∀ a ∈ l, r a = 0x54) (s : Has p r) : Has (floorC k) r := by
  unfold floorC
  rw [e]
  refine Has.app (fun d hd => ?_) s
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
  simpa [VS.mem] using h a ha

theorem floor_in {r : Ram} {k : Fin 6} (h : Has (floorC k) r) : Has (floorD ⟨k.val, by omega⟩) r := by
  unfold floorD; rw [dif_pos k.isLt]; exact h

/-- `Falling.spot_of`. -/
theorem floor_of {r : Ram} (h : Soled r) : ∃ k, Has (floorD k) r := by
  have even (e : r 0x6D &&& 1 = 0) (l : r 0x86 < 0xF4) : ∃ k, Has (floorC k) r := by
    have even : evenV.mem (r 0x6D) = true := mem_bytes.2 (by simpa using e)
    by_cases h1 : r 0x86 < 0x80
    · exact ⟨2, floor_has rfl h.most (two even (by simpa using h1) rfl)⟩
    · exact ⟨3, floor_has rfl h.most (two even (by simpa using ⟨UInt8.not_lt.1 h1, l⟩) rfl)⟩
  rcases h.rest with a | e | l | ⟨a, l⟩
  · exact ⟨0, floor_in (k := 0) (floor_has rfl a fun d hd => absurd hd List.not_mem_nil)⟩
  · by_cases h2 : r 0x86 < 0xF4
    · obtain ⟨k, h⟩ := even e h2; exact ⟨_, floor_in h⟩
    have even : evenV.mem (r 0x6D) = true := mem_bytes.2 (by simpa using e)
    by_cases h3 : r 0x86 < 0xFD
    · exact ⟨4, floor_in (k := 4) (floor_has rfl h.most (two even (by simpa using ⟨UInt8.not_lt.1 h2, h3⟩) rfl))⟩
    · exact ⟨5, floor_in (k := 5) (floor_has rfl h.most (two even (by simpa using h3) rfl))⟩
  · by_cases e : r 0x6D &&& 1 = 0
    · obtain ⟨k, h⟩ := even e (UInt8.lt_trans l (by decide)); exact ⟨_, floor_in h⟩
    · exact ⟨1, floor_in (k := 1) (floor_has rfl h.most (two (mem_bytes.2 (odd_of e)) (by simpa using l) rfl))⟩
  · by_cases e : r 0x6D &&& 1 = 0
    · obtain ⟨k, h⟩ := even e (UInt8.lt_trans l (by decide)); exact ⟨_, floor_in h⟩
    by_cases h1 : r 0x86 < 0x74
    · exact ⟨1, floor_in (k := 1) (floor_has rfl h.most (two (mem_bytes.2 (odd_of e)) (by simpa using h1) rfl))⟩
    · refine ⟨6, ?_⟩
      show Has floor31 r
      refine Has.app (fun d hd => ?_) (two (mem_bytes.2 (odd_of e)) (by simpa using ⟨UInt8.not_lt.1 h1, l⟩) rfl)
      obtain ⟨a', ha, rfl⟩ := List.mem_map.1 hd
      simpa [VS.mem] using a a' ha

theorem roof_has {r : Ram} (m : passing.Mem r) (tiles : ∀ a ∈ restRows, caught (r a) = false) {k : Fin 6} {l : List UInt16} {p : Cells} (e : roofs[k.val] = (l, p)) (h : ∀ a ∈ l, soft (r a) = false) (s : Has p r) :
    Has (roofC k) r := by
  unfold roofC
  rw [e]
  refine Has.app (fun d hd => ?_) s
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
  refine mem_bytes.2 ?_
  simp only [m.glob a, tiles a ha, Bool.true_and, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff]
  by_cases c : a ∈ l
  · exact .inr (h a c)
  · exact .inl (by simpa using c)

/-- `Falling.crown_of`. -/
theorem roof_of {r : Ram} (m : passing.Mem r) (h : Overhead r) : ∃ k, Has (roofC k) r := by
  by_cases o : r 0x6D &&& 1 = 0
  · rcases h.rest with a | e | l
    · exact ⟨0, roof_has m h.tiles rfl a fun d hd => absurd hd List.not_mem_nil⟩
    · rw [o] at e; exact absurd e (by decide)
    · have even : evenV.mem (r 0x6D) = true := mem_bytes.2 (by simpa using o)
      by_cases h1 : r 0x86 < 0x80
      · exact ⟨4, roof_has m h.tiles rfl h.most (two even (by simpa using h1) rfl)⟩
      · exact ⟨5, roof_has m h.tiles rfl h.most (two even (by simpa using ⟨UInt8.not_lt.1 h1, l⟩) rfl)⟩
  · have odd : oddV.mem (r 0x6D) = true := mem_bytes.2 (odd_of o)
    by_cases h1 : r 0x86 < 0x80
    · exact ⟨1, roof_has m h.tiles rfl h.most (two odd (by simpa using h1) rfl)⟩
    by_cases h2 : r 0x86 < 0xF8
    · exact ⟨2, roof_has m h.tiles rfl h.most (two odd (by simpa using ⟨UInt8.not_lt.1 h1, h2⟩) rfl)⟩
    · exact ⟨3, roof_has m h.tiles rfl h.most (two odd (by simpa using h2) rfl)⟩

theorem brow_has {r : Ram} (m : passing.Mem r) (h : Falling.Bare r) : Has browC r := fun d hd => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
  refine mem_bytes.2 ?_
  simp only [m.glob a, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact h a ha

/-! ## The pieces -/

/-- Every fact of `l'` is one of `l`. -/
def gives (l l' : Cells) : Bool := l'.all fun d => l.any fun e => e.1 == d.1 && e.2.sub d.2
theorem has_gives {l l' : Cells} {r : Ram} (h : Has l r) (g : gives l l' = true) : Has l' r := fun d hd => by
  obtain ⟨e, he, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 g d hd)
  simp only [Bool.and_eq_true, beq_iff_eq] at k
  rw [← k.1]; exact VS.sub_sound k.2 (h e he)

/-- `$747` and `$70B` in all of it. -/
def hurtQ : Cells := [(0x747, bytes (within 0xC9 0xEF)), (0x70B, .set [0, 1])]

variable {c d : Plan.Core} {l : Cells} {pc : UInt16} {s : UInt8}

theorem mid_has (h : Shrink.Mid pc s l c) : Has l c.p.ram := fun x hx => h.cells x (List.mem_append_left _ hx)
theorem hurt_has (h : Shrink.Mid 0xB15A 0xF7 (hurtC [0, 1] ++ homeC) c) : Has hurtQ c.p.ram := has_gives (mid_has h) (by native_decide)

/-- What a piece leaves of the counts. -/
theorem quiet_has {m : Follow} (hm : ∀ i ∈ quiet, i ∈ m.held) {r r' : Ram} (t : m.Still r r') (h : Has hurtQ r) : Has hurtQ r' ∧ ∀ a ∈ ([0x746, 0x7F8] : List UInt16), r' a = r a :=
  ⟨h.same fun x hx => t.1 _ (hm _ (by revert x; decide)), fun a ha => t.1 a (hm a (by revert a; decide))⟩

theorem head_quiet : ∀ i ∈ quiet, i ∈ headM.held := by decide
theorem land_quiet : ∀ i ∈ quiet, i ∈ landM.held := by decide

/-- From his feet on, from facts that give `touchC`. -/
theorem feet_on (h : Shrink.Mid 0xDCF6 0xF5 l d) (q : Has hurtQ d.p.ram) (g : gives (l ++ hurtQ) touchC = true) : Thru passing.spec [] d (Touches (fun s x => Poised s x ∨ Shrink.Rested s x ∨ x 0x0E = 4) d) :=
  Shrink.feet_run (h.with (has_gives ((mid_has h).app q) g))

/-- **He lands**, from the test of his feet on. -/
theorem land_on {l0 : Cells} {k : Fin 7} (h : Shrink.Mid 0xDCF6 0xF5 l0 d) (q : Has hurtQ d.p.ram) (f : Has (floorD k) d.p.ram)
    (g : gives l0 (airC sunkY downV [0, 1, 2] ++ feetC ++ onC) = true) : Thru passing.spec [] d (Touches (fun _ x => x 0x0E = 4 ∨ x 0x1D = 0 ∧ x 0xCE = 0xB0 ∧ x 0x9F = 0) d) := by
  have hi : Has (landD k) d.p.ram := by
    unfold landD; rw [List.append_assoc, List.append_assoc]
    exact f.app (by rw [← List.append_assoc]; exact has_gives (mid_has h) g)
  refine (Mapped.piece_of (landsD k) (by native_decide) (h.with hi)).bind fun e ⟨⟨l', hl, m⟩, sv, t⟩ => ?_
  obtain rfl := List.mem_singleton.1 hl
  obtain ⟨q', ck⟩ := quiet_has land_quiet t q
  have hm := mid_has m
  refine (Shrink.side_run (m.with (has_gives (hm.app q') (by native_decide)))).mono fun x A => A.behind sv ck fun w => ?_
  rcases w with w | w
  · right
    refine ⟨?_, ?_, ?_⟩
    · rw [w 0x1D (by decide)]; simpa [VS.mem] using hm (0x1D, .set [0]) (by simp [landedC])
    · rw [w 0xCE (by decide)]; simpa [VS.mem] using hm (0xCE, .set [0xB0]) (by simp [landedC])
    · rw [w 0x9F (by decide)]; simpa [VS.mem] using hm (0x9F, .set [0]) (by simp [landedC])
  · exact .inl w

private theorem sunk_mem {y : UInt8} (h : 0xB0 ≤ y) (k : y < 0xB5) : sunkY.mem y = true := by
  have : y = 0xB0 ∨ y = 0xB1 ∨ y = 0xB2 ∨ y = 0xB3 ∨ y = 0xB4 := by bv_decide
  simpa [sunkY, VS.mem] using this

theorem on_has (h : Shrink.Mid 0xB15A 0xF7 (hurtC [0, 1] ++ homeC) c) (one : c.p.ram 0xB5 = 1) : Has onC c.p.ram := fun x hx => by
  simp only [onC, homeC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact h.cells _ (by simp [hurtC])
  · simp [VS.mem, one]
  · exact h.cells _ (by simp [homeC])
  · exact h.cells _ (by simp [homeC])

theorem air_has {r : Ram} {y v : VS} {u : List UInt8} (a : y.mem (r 0xCE) = true) (b : v.mem (r 0x9F) = true) (e : r 0x1D ∈ u) : Has (airC y v u) r := fun x hx => by
  simp only [airC, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact a
  · exact b
  · simpa [VS.mem] using e

/-- The head's piece leaves the floor. -/
theorem floor_kept {r r' : Ram} {k : Fin 7} (t : headM.Still r r') (f : Has (floorD k) r) : Has (floorD k) r' :=
  f.same fun x hx => t.1 _ ((by native_decide : ∀ k, ∀ x ∈ floorD k, x.1 ∈ headM.held) k x hx)

variable (h : Shrink.Mid 0xB15A 0xF7 (hurtC [0, 1] ++ homeC) c) (st : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (one : c.p.ram 0xB5 = 1)
include h st one

theorem floor_run (f : Soled c.p.ram) (b : Falling.Bare c.p.ram) (lo : 0xB0 ≤ c.p.ram 0xCE) (hi : c.p.ram 0xCE < 0xB5) (dn : c.p.ram 0x9F < 0x80) :
    Thru passing.spec [] c (Touches (fun _ x => x 0x0E = 4 ∨ x 0x1D = 0 ∧ x 0xCE = 0xB0 ∧ x 0x9F = 0) c) := by
  obtain ⟨k, f⟩ := floor_of f
  have hs : Has (sinkD k) c.p.ram := ((f.app (brow_has h.mem b)).app (air_has (sunk_mem lo hi) (mem_bytes.2 (by simpa using dn)) (by simpa using st))).app (on_has h one)
  refine (Mapped.piece_of (sinksD k) (by native_decide) (h.with hs)).bind fun d ⟨⟨l', hl, m⟩, sv, t⟩ => ?_
  obtain rfl := List.mem_singleton.1 hl
  obtain ⟨q, ck⟩ := quiet_has head_quiet t (hurt_has h)
  exact (land_on m q (floor_kept t f) (by native_decide)).mono fun x A => A.behind sv ck id

theorem rise_run (o : Overhead c.p.ram) (lo : 0xA2 ≤ c.p.ram 0xCE) (hi : c.p.ram 0xCE < 0xB0) (up : 0x80 ≤ c.p.ram 0x9F) (n : c.p.ram 0x9F ≠ 0xFE) :
    Thru passing.spec [] c (Touches (fun _ x => x 0x0E = 4 ∨ x 0x9F ≠ 0xFE) c) := by
  obtain ⟨k, f⟩ := roof_of h.mem o
  have hs : Has (riseIn k) c.p.ram := (f.app (air_has (mem_bytes.2 (by simpa using ⟨lo, hi⟩)) (mem_bytes.2 (by simpa using ⟨up, n⟩)) (by simpa using st))).app (on_has h one)
  refine (Mapped.piece_of (rises k) (by native_decide) (h.with hs)).bind fun d ⟨⟨l', hl, m⟩, sv, t⟩ => ?_
  obtain ⟨q, ck⟩ := quiet_has head_quiet t (hurt_has h)
  have g : gives (l' ++ hurtQ) touchC = true := (by native_decide : ∀ l ∈ riseOut, gives (l ++ hurtQ) touchC = true) l' hl
  have v : d.p.ram 0x9F ≠ 0xFE := by
    have hm := mid_has m
    simp only [riseOut, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have := mem_bytes.1 (hm (0x9F, upV) (by simp [airC]))
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this; exact this.2
    · have : d.p.ram 0x9F = 1 := by simpa [VS.mem] using hm (0x9F, .set [1]) (by simp [airC])
      rw [this]; decide
  refine (feet_on m q g).mono fun x A => A.behind sv ck fun w => ?_
  rcases w with w | w | w
  · exact .inr (by rw [w 0x9F (by decide)]; exact v)
  · exact .inr (by rw [w.speed]; decide)
  · exact .inl w

omit st in
theorem wait_run (o : Overhead c.p.ram) (f : Soled c.p.ram) (up : c.p.ram 0x1D = 1) (y : c.p.ram 0xCE = 0xB0) (v : c.p.ram 0x9F = 0xFB ∨ c.p.ram 0x9F = 0xFC) :
    Thru passing.spec [] c (Touches (fun _ x => x 0x0E = 4 ∨ (x 0x1D = 1 ∧ (x 0x9F = 0xFB ∨ x 0x9F = 0xFC)) ∨ (x 0x1D = 0 ∧ x 0xCE = 0xB0 ∧ x 0x9F = 0)) c) := by
  obtain ⟨k, r⟩ := roof_of h.mem o
  obtain ⟨j, f⟩ := floor_of f
  have hs : Has (waitIn k) c.p.ram := (r.app (air_has (by simp [VS.mem, y]) (by simpa [leapV, VS.mem] using v) (by simp [up]))).app (on_has h one)
  refine (Mapped.piece_of (waits k) (by native_decide) (h.with hs)).bind fun d ⟨⟨l', hl, m⟩, sv, t⟩ => ?_
  obtain ⟨q, ck⟩ := quiet_has head_quiet t (hurt_has h)
  have hm := mid_has m
  simp only [waitOut, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · have d1 : d.p.ram 0x1D = 1 := by simpa [VS.mem] using hm (0x1D, .set [1]) (by simp [airC])
    have d9 : d.p.ram 0x9F = 0xFB ∨ d.p.ram 0x9F = 0xFC := by simpa [leapV, VS.mem] using hm (0x9F, leapV) (by simp [airC])
    have dC : d.p.ram 0xCE = 0xB0 := by simpa [VS.mem] using hm (0xCE, .set [0xB0]) (by simp [airC])
    refine (feet_on m q (by native_decide)).mono fun x A => A.behind sv ck fun w => ?_
    rcases w with w | w | w
    · exact .inr (.inl ⟨(w 0x1D (by decide)).trans d1, by rw [w 0x9F (by decide)]; exact d9⟩)
    · exact .inr (.inr ⟨w.stands, by rw [w.height, dC]; decide, w.speed⟩)
    · exact .inl w
  · exact (land_on m q (floor_kept t f) (by native_decide)).mono fun x A => A.behind sv ck fun w => w.imp id .inr

omit one in
/-- **What the tiles say of the collision.** -/
theorem tells_run (over : Overhead c.p.ram) (soled : Soled c.p.ram) :
    Thru passing.spec [] c (fun d => Shrink.Mid 0xB15D 0xF7 (doneC [0, 1]) d ∧ (∀ a ∈ saved, d.p.ram a = c.p.ram a) ∧ (∀ a ∈ ([0x746, 0x7F8] : List UInt16), d.p.ram a = c.p.ram a) ∧
      Tells c.p.ram d.p.ram) := by
  suffices k : Thru passing.spec [] c (Touches Tells c) from k.mono fun _ A => ⟨A.mid, A.saved, A.clock, A.does⟩
  by_cases zero : c.p.ram 0xB5 = 0
  · have no : ¬ c.p.ram 0xB5 = 1 := by rw [zero]; decide
    exact (sky_run h st zero).mono fun d A => ⟨A.mid, A.saved, A.clock, ⟨fun o => absurd o no, fun o => absurd o no, fun o => absurd o no, fun _ => A.does⟩⟩
  by_cases one : c.p.ram 0xB5 = 1
  rotate_left
  · exact (Shrink.any_run h st).mono fun d A => ⟨A.mid, A.saved, A.clock, ⟨fun o => absurd o one, fun o => absurd o one, fun o => absurd o one, fun o => (o.elim zero fun k => one k.1).elim⟩⟩
  by_cases B : Arcs.Bald c.p.ram ∧ Arcs.HillsBy 19712 c.p.ram
  · have y : c.p.ram 0xCE < 0x80 := B.1.2.elim (fun k => UInt8.lt_trans k.1 (by decide)) (·.2.1)
    have no {v : UInt8} (hv : 0x80 ≤ v) (k : v ≤ c.p.ram 0xCE) : False := u8_absurd y (UInt8.le_trans hv k)
    exact (bald_run h st one B.1 B.2).mono fun d A => ⟨A.mid, A.saved, A.clock,
      ⟨fun _ k => (no (by decide) k).elim, fun _ k => (no (by decide) k).elim, fun _ _ k => (no (by decide) (UInt8.le_of_eq k.symm)).elim, fun _ => A.does⟩⟩
  have noskip {x : Ram} : c.p.ram 0xB5 = 0 ∨ c.p.ram 0xB5 = 1 ∧ Arcs.Bald c.p.ram ∧ Arcs.HillsBy 19712 c.p.ram → Floats c.p.ram x := fun o => (o.elim zero fun k => B k.2).elim
  by_cases b0 : 0xB0 ≤ c.p.ram 0xCE
  · have norise {P : Prop} (k : c.p.ram 0xCE < 0xB0) : P := (u8_absurd k b0).elim
    by_cases dn : c.p.ram 0x9F < 0x80
    · have noleap {P : Prop} (v : c.p.ram 0x9F = 0xFB ∨ c.p.ram 0x9F = 0xFC) : P := by rcases v with v | v <;> (rw [v] at dn; exact absurd dn (by decide))
      by_cases b5 : c.p.ram 0xCE < 0xB5
      · exact (floor_run h st one soled over.bare b0 b5 dn).mono fun d A => ⟨A.mid, A.saved, A.clock,
          ⟨fun _ _ _ _ => A.does.imp id fun k => ⟨k.1, k.2.1⟩, fun _ _ k => norise k, fun _ _ _ v => noleap v, noskip⟩⟩
      · exact (Shrink.any_run h st).mono fun d A => ⟨A.mid, A.saved, A.clock, ⟨fun _ _ k => absurd k b5, fun _ _ k => norise k, fun _ _ _ v => noleap v, noskip⟩⟩
    · by_cases w : c.p.ram 0x1D = 1 ∧ c.p.ram 0xCE = 0xB0 ∧ (c.p.ram 0x9F = 0xFB ∨ c.p.ram 0x9F = 0xFC)
      · exact (wait_run h one over soled w.1 w.2.1 w.2.2).mono fun d A => ⟨A.mid, A.saved, A.clock, ⟨fun _ _ _ k => absurd k dn, fun _ _ k => norise k, fun _ _ _ _ => A.does, noskip⟩⟩
      · exact (Shrink.any_run h st).mono fun d A => ⟨A.mid, A.saved, A.clock, ⟨fun _ _ _ k => absurd k dn, fun _ _ k => norise k, fun _ a b v => absurd ⟨a, b, v⟩ w, noskip⟩⟩
  · have nofloor {P : Prop} (k : 0xB0 ≤ c.p.ram 0xCE) : P := absurd k b0
    by_cases w : 0xA2 ≤ c.p.ram 0xCE ∧ 0x80 ≤ c.p.ram 0x9F ∧ c.p.ram 0x9F ≠ 0xFE
    · exact (rise_run h st one over w.1 (UInt8.not_le.1 b0) w.2.1 w.2.2).mono fun d A => ⟨A.mid, A.saved, A.clock,
        ⟨fun _ k => nofloor k, fun _ _ _ _ _ => A.does, fun _ _ k => nofloor (UInt8.le_of_eq k.symm), noskip⟩⟩
    · exact (Shrink.any_run h st).mono fun d A => ⟨A.mid, A.saved, A.clock, ⟨fun _ k => nofloor k, fun _ a _ b n => absurd ⟨a, b, n⟩ w, fun _ _ k => nofloor (UInt8.le_of_eq k.symm), noskip⟩⟩

#print axioms tells_run
end Smb.Level.Surface.Perched
