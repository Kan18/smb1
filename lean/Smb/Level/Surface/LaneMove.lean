import Smb.Level.Surface.LaneGait
import Smb.Level.Room.CalmDown

/-!
# His speed, his height and his box behind his routine

`Gait r`, `Spot r`: one of `gaits`, one of `spots`. `moves`: from `$B0E9` to `$B15A` his routine is `M` (`Stepped` or `Sizing`), and behind it `Gait` holds again and `Boxy`, what the box just made says
about his height. The two are joined at the first visit of `$B15A`.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- `Area.moveAt`, at the first visit of `$B15A`. -/
theorem Area.moveTo {A : Area} {hints : String} {es : List UInt8} {more : Cells} (hp : A.stretchAt hints es more = true)
    {c : Plan.Core} (h : At 0xB0E9 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h8 : c.p.ram 0x0E ∈ es)
    (hm : ∀ d ∈ more, d.2.mem (c.p.ram d.1) = true) (m : A.Mem c.p.ram) {P : Prop} {f : Ram → Ram}
    (val : ∀ ks, stillRows ks = true → Inv ks c.p.ram → P → Thru A.spec playerAvoid c (Smb.Sim.Stage (Inv ks) (f c.p.ram) 0xB15A 0xF7)) :
    Thru A.spec (0xB15A :: V) c fun c' => A.Across 0xB15A 0xF7 moveRanges c.p.ram c' ∧ Fall.Dry c.p.ram ∧ (P → AgreeM c'.p.ram (f c.p.ram)) := by
  simp only [Area.stretchAt, Bool.and_eq_true, List.any_eq_true, List.mem_range] at hp
  obtain ⟨⟨⟨⟨hst, h778⟩, h704⟩, h70E⟩, n, hn, hb⟩ := hp
  have dry : Fall.Dry c.p.ram := ⟨zero_mem h704 (m.glob _), zero_mem h70E (m.glob _)⟩
  have table := Area.stretch hst h hf (fun d hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · simpa [VS.mem] using h8
    · exact hm d hd) m
  by_cases w : P
  · have val := val moveRows moveRows_still ⟨⟨_, List.mem_singleton.2 rfl, fun d hd => by
        rw [List.mem_singleton.1 hd]; exact VS.sub_sound h778 (m.glob 0x778)⟩, (m.rel n hn).2 hb⟩ w
    exact (table.join (fun _ q => q.here.pc) val (by decide) (fun _ q => q.here.pc) fun δ _ t q ok => jsr_ok t q.here ok).mono
      fun c' ⟨q, v⟩ => ⟨q, dry, fun _ => v.agree⟩
  · exact table.mono fun c' q => ⟨q, dry, fun s => absurd s w⟩

end Smb.Level.Play

namespace Smb.Level.Surface.Lanes
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Bed Stride

variable {r r' : Ram} {c c' : Plan.Core} {A : Area} {l : Cells}

def Gait (r : Ram) : Prop := ∃ l ∈ gaits, Has l r
def Spot (r : Ram) : Prop := ∃ l ∈ spots, Has l r

/-! ## The cells one by one -/

theorem Has.at_ {a : UInt16} {v : VS} (h : Has l r) (m : (a, v) ∈ l) : v.mem (r a) = true := h _ m
theorem has_cons {a : UInt16} {v : VS} (h : v.mem (r a) = true) (t : Has l r) : Has ((a, v) :: l) r := fun d hd => (List.mem_cons.1 hd).elim (fun e => e ▸ h) (t d)
theorem has_nil : Has [] r := fun _ h => absurd h List.not_mem_nil
theorem set_mem {l : List UInt8} {u : UInt8} : (VS.set l).mem u = true ↔ u ∈ l := by simp [VS.mem]
theorem nat_byte {u : UInt8} {n : Nat} : u.toNat = n → u = UInt8.ofNat n := fun h => by rw [← h]; simp

theorem on_iff {lo hi : Nat} : Has (onC lo hi) r ↔ r 0xB5 = 1 ∧ lo ≤ (r 0xCE).toNat ∧ (r 0xCE).toNat < hi := by
  constructor
  · intro h
    have a := h (0xB5, .set [1]) (by simp [onC]); have b := h (0xCE, bytes fun u => decide (lo ≤ u.toNat ∧ u.toNat < hi)) (by simp [onC])
    exact ⟨by simpa [VS.mem] using a, by simpa using mem_bytes.1 b⟩
  · rintro ⟨a, b⟩
    exact has_cons (by simp [VS.mem, a]) (has_cons (mem_bytes.2 (by simpa using b)) has_nil)
theorem fresh_iff : Has freshC r ↔ r 0x709 = 0x28 ∧ r 0x70A = 0x28 := by simp [Has, freshC, VS.mem]
theorem frac_iff {i : Nat} {u : UInt8} : (frac i).mem u = true ↔ 40 * i ≤ u.toNat ∧ u.toNat < 40 * i + 40 := by unfold frac; rw [mem_bytes]; simp

/-! ## The classes of his speed -/

/-- `gaits`, spelled out. -/
inductive Pace (r : Ram) : Prop
  | lept (h : r 0x70A = 0x70 ∨ r 0x70A = 0x60 ∨ r 0x70A = 0x90)
  | new (h : r 0x70A = 0x28) (h' : r 0x709 = 0) (y : r 0xB5 = 1) (low : (r 0xCE).toNat < 160) (v : r 0x9F = 0 ∨ r 0x9F = 1)
  | fall (h : r 0x709 = 0x28 ∧ r 0x70A = 0x28) (v : (r 0x9F).toNat ≤ 4)
  | fast (h : r 0x709 = 0x28 ∧ r 0x70A = 0x28) (v : r 0x9F = 4 ∨ r 0x9F = 5) (f : (r 0x433).toNat < 128)
  | slow (h : r 0x709 = 0x28 ∧ r 0x70A = 0x28) (v : 0xFD ≤ (r 0x9F).toNat)
  | climb (h : r 0x709 = 0x28 ∧ r 0x70A = 0x28) (i : Nat) (hi : i < 7) (v : r 0x9F = 0xFC) (f : 40 * i ≤ (r 0x433).toNat ∧ (r 0x433).toNat < 40 * i + 40) (y : r 0xB5 = 1)
    (low : 160 - 4 * i ≤ (r 0xCE).toNat)

theorem byte_in {l : List UInt8} (p : UInt8 → Bool) (ok : allBytes.all (fun u => p u == l.contains u) = true) {u : UInt8} : (VS.set l).mem u = true ↔ p u = true := by
  have m : u ∈ allBytes := List.mem_map.2 ⟨u.toNat, List.mem_range.2 u.toNat_lt, by simp⟩
  have := List.all_eq_true.1 ok u m
  simp only [beq_iff_eq] at this
  rw [this]; simp [VS.mem]

theorem fc_head : fcC.head!.2 = .set [0xFC] := rfl
theorem climb_has {i : Nat} : Has (climbC i) r ↔ (r 0x709 = 0x28 ∧ r 0x70A = 0x28) ∧ r 0x9F = 0xFC ∧ (40 * i ≤ (r 0x433).toNat ∧ (r 0x433).toNat < 40 * i + 40) ∧ r 0xB5 = 1 ∧ 160 - 4 * i ≤ (r 0xCE).toNat := by
  constructor
  · intro h
    refine ⟨fresh_iff.1 h.left, ?_, frac_iff.1 (h.right (0x433, frac i) (by simp)), ?_, ?_⟩
    · have := h.right (0x9F, fcC.head!.2) (by simp); rw [fc_head] at this; simpa [VS.mem] using this
    · have := h.right (0xB5, .set [1]) (by simp); simpa [VS.mem] using this
    · have := h.right (0xCE, bytes fun u => decide (160 - 4 * i ≤ u.toNat)) (by simp); simpa using mem_bytes.1 this
  · rintro ⟨a, b, d, e, f⟩
    exact (fresh_iff.2 a).app (has_cons (by rw [fc_head]; simp [VS.mem, b]) (has_cons (frac_iff.2 d) (has_cons (mem_bytes.2 (by simpa using f)) (has_cons (by simp [VS.mem, e]) has_nil))))

theorem lept_has : Has leptC r ↔ r 0x70A = 0x70 ∨ r 0x70A = 0x60 ∨ r 0x70A = 0x90 := by simp [Has, leptC, leapV, VS.mem]
theorem fall_has : Has fallC r ↔ (r 0x709 = 0x28 ∧ r 0x70A = 0x28) ∧ (r 0x9F).toNat ≤ 4 := by
  have k : (VS.set [0, 1, 2, 3, 4]).mem (r 0x9F) = true ↔ (r 0x9F).toNat ≤ 4 := (byte_in (fun u => decide (u.toNat ≤ 4)) (by native_decide)).trans (by simp)
  exact ⟨fun h => ⟨fresh_iff.1 h.left, k.1 (h.right (0x9F, _) (by simp))⟩, fun h => (fresh_iff.2 h.1).app (has_cons (k.2 h.2) has_nil)⟩
theorem slow_has : Has slowC r ↔ (r 0x709 = 0x28 ∧ r 0x70A = 0x28) ∧ 0xFD ≤ (r 0x9F).toNat := by
  have k : (VS.set [0xFD, 0xFE, 0xFF]).mem (r 0x9F) = true ↔ 0xFD ≤ (r 0x9F).toNat := (byte_in (fun u => decide (0xFD ≤ u.toNat)) (by native_decide)).trans (by simp)
  exact ⟨fun h => ⟨fresh_iff.1 h.left, k.1 (h.right (0x9F, _) (by simp))⟩, fun h => (fresh_iff.2 h.1).app (has_cons (k.2 h.2) has_nil)⟩
theorem half_iff {u : UInt8} : (bytes fun u => decide (u < 0x80)).mem u = true ↔ u.toNat < 128 := by
  rw [mem_bytes, decide_eq_true_eq, UInt8.lt_iff_toNat_lt]; rfl
theorem fast_has : Has fastC r ↔ (r 0x709 = 0x28 ∧ r 0x70A = 0x28) ∧ (r 0x9F = 4 ∨ r 0x9F = 5) ∧ (r 0x433).toNat < 128 := by
  constructor
  · intro h
    exact ⟨fresh_iff.1 h.left, by simpa [VS.mem] using h.right (0x9F, .set [4, 5]) (by simp), half_iff.1 (h.right (0x433, bytes fun u => decide (u < 0x80)) (by simp))⟩
  · rintro ⟨a, b, d⟩
    exact (fresh_iff.2 a).app (has_cons (by simpa [VS.mem] using b) (has_cons (half_iff.2 d) has_nil))
theorem low_has : Has lowNew r ↔ r 0xB5 = 1 ∧ (r 0xCE).toNat < 160 ∧ (r 0x9F = 0 ∨ r 0x9F = 1) := by
  constructor
  · intro h; have a := on_iff.1 h.left; exact ⟨a.1, a.2.2, by simpa [VS.mem] using h.right (0x9F, .set [0, 1]) (by simp)⟩
  · rintro ⟨a, b, d⟩; exact (on_iff.2 ⟨a, Nat.zero_le _, b⟩).app (has_cons (by simpa [VS.mem] using d) has_nil)
theorem new_has : Has newC r ↔ r 0x70A = 0x28 ∧ r 0x709 = 0 ∧ r 0xB5 = 1 ∧ (r 0xCE).toNat < 160 ∧ (r 0x9F = 0 ∨ r 0x9F = 1) := by
  constructor
  · intro h
    exact ⟨by simpa [VS.mem] using h.left (0x70A, .set [0x28]) (by simp), by simpa [VS.mem] using h.left (0x709, .set [0]) (by simp), low_has.1 h.right⟩
  · rintro ⟨a, b, d⟩; exact Has.app (has_cons (by simp [VS.mem, a]) (has_cons (by simp [VS.mem, b]) has_nil)) (low_has.2 d)

theorem gait_iff : Gait r ↔ Pace r := by
  constructor
  · rintro ⟨l, hl, h⟩
    simp only [gaits, List.cons_append, List.nil_append, List.mem_cons, List.mem_map, List.mem_range] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩
    · exact .lept (lept_has.1 h)
    · obtain ⟨a, b, d, e, f⟩ := new_has.1 h; exact .new a b d e f
    · obtain ⟨a, b⟩ := fall_has.1 h; exact .fall a b
    · obtain ⟨a, b, d⟩ := fast_has.1 h; exact .fast a b d
    · obtain ⟨a, b⟩ := slow_has.1 h; exact .slow a b
    · obtain ⟨a, b, d, e, f⟩ := climb_has.1 h; exact .climb a i hi b d e f
  · intro h
    have m {l : Cells} (hl : l ∈ gaits) (h : Has l r) : Gait r := ⟨l, hl, h⟩
    cases h with
    | lept h => exact m (by simp [gaits]) (lept_has.2 h)
    | new a b d e f => exact m (l := newC) (by simp [gaits]) (new_has.2 ⟨a, b, d, e, f⟩)
    | fall a b => exact m (l := fallC) (by simp [gaits]) (fall_has.2 ⟨a, b⟩)
    | fast a b d => exact m (l := fastC) (by simp [gaits]) (fast_has.2 ⟨a, b, d⟩)
    | slow a b => exact m (l := slowC) (by simp [gaits]) (slow_has.2 ⟨a, b⟩)
    | climb a i hi b d e f => exact m (l := climbC i) (by simp only [gaits, List.mem_append, List.mem_map, List.mem_range]; exact .inr ⟨i, hi, rfl⟩) (climb_has.2 ⟨a, b, d, e, f⟩)

/-! ## One frame of it -/

theorem good_slowly (h : Has slowly r) : Pace r := by
  have k : (VS.set [0xFD, 0xFE, 0xFF, 0, 1, 2, 3, 4]).mem (r 0x9F) = true ↔ 0xFD ≤ (r 0x9F).toNat ∨ (r 0x9F).toNat ≤ 4 :=
    (byte_in (fun u => decide (0xFD ≤ u.toNat ∨ u.toNat ≤ 4)) (by native_decide)).trans (by simp)
  rcases k.1 (h.right (0x9F, _) (by simp)) with v | v
  · exact .slow (fresh_iff.1 h.left) v
  · exact .fall (fresh_iff.1 h.left) v

/-- What is behind each step is one of `gaits`. -/
theorem steps_good : ∀ s ∈ gaitSteps, ∀ l ∈ s.2, Has l r → Pace r := by
  have g {l : Cells} (hl : l ∈ gaits) (h : Has l r) : Pace r := gait_iff.1 ⟨l, hl, h⟩
  have c0 (i : Nat) (h : Has (climbC i) r) : Pace r := by
    obtain ⟨a, b, d, e, f⟩ := climb_has.1 h
    have := (r 0x433).toNat_lt
    exact .climb a i (by omega) b d e f
  have L : Has leptC r → Pace r := fun h => .lept (lept_has.1 h)
  have F : Has fallC r → Pace r := g (by simp [gaits])
  have Q : Has fastC r → Pace r := g (by simp [gaits])
  have S : Has slowC r → Pace r := g (by simp [gaits])
  have N : Has newC r → Pace r := g (by simp [gaits])
  intro s hs l hl
  simp only [gaitSteps, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;> rcases hl with rfl | rfl | rfl | rfl <;> first | exact L | exact F | exact Q | exact S | exact N | exact good_slowly | exact c0 _

theorem run_iff {a b : Nat} {u : UInt8} : (bytes fun u => decide (a ≤ u.toNat ∧ u.toNat < b)).mem u = true ↔ a ≤ u.toNat ∧ u.toNat < b := by rw [mem_bytes]; simp

theorem at_step (i : Nat) (h : i < gaitSteps.length) : gaitSteps[i] ∈ gaitSteps := List.getElem_mem h

/-- One of the steps is his. -/
theorem step_of (p : Pace r) : ∃ s ∈ gaitSteps, Has s.1 r := by
  have w {x : Cells × List Cells} (m : x ∈ gaitSteps) (h : Has x.1 r) : ∃ s ∈ gaitSteps, Has s.1 r := ⟨x, m, h⟩
  have one {a : UInt16} {v : UInt8} (h : r a = v) : Has [(a, .set [v])] r := has_cons (by simp [VS.mem, h]) has_nil
  have n := (r 0x433).toNat_lt
  cases p with
  | lept h =>
    rcases h with h | h | h
    · exact w (x := ([(0x70A, .set [0x70])], [leptC])) (by simp [gaitSteps]) (one h)
    · exact w (x := ([(0x70A, .set [0x60])], [leptC])) (by simp [gaitSteps]) (one h)
    · exact w (x := ([(0x70A, .set [0x90])], [leptC])) (by simp [gaitSteps]) (one h)
  | new a b d e f => exact w (at_step 3 (by decide)) (new_has.2 ⟨a, b, d, e, f⟩)
  | fall a v =>
    have four (h : (r 0x9F).toNat = 4) {x y : Nat} (f : x ≤ (r 0x433).toNat ∧ (r 0x433).toNat < y) : Has (fourC x y) r :=
      (fresh_iff.2 a).app (has_cons (by simp [VS.mem, nat_byte h]) (has_cons (run_iff.2 f) has_nil))
    rcases Nat.lt_or_ge (r 0x9F).toNat 4 with v4 | v4
    · refine w (at_step 4 (by decide)) ?_
      exact (fresh_iff.2 a).app (has_cons (((byte_in (fun u => decide (u.toNat < 4)) (by native_decide)).trans (by simp)).2 v4) has_nil)
    · have v4 : (r 0x9F).toNat = 4 := by omega
      rcases Nat.lt_or_ge (r 0x433).toNat 0x58 with f | f
      · exact w (at_step 5 (by decide)) (four v4 ⟨Nat.zero_le _, f⟩)
      · rcases Nat.lt_or_ge (r 0x433).toNat 0xD8 with f' | f'
        · exact w (at_step 6 (by decide)) (four v4 ⟨f, f'⟩)
        · exact w (at_step 7 (by decide)) (four v4 ⟨f', n⟩)
  | fast a v f =>
    have go {x y : Nat} (f : x ≤ (r 0x433).toNat ∧ (r 0x433).toNat < y) : Has (fastBut x y) r :=
      (fresh_iff.2 a).app (has_cons (by simpa [VS.mem] using v) (has_cons (run_iff.2 f) has_nil))
    rcases Nat.lt_or_ge (r 0x433).toNat 0x58 with g | g
    · exact w (at_step 8 (by decide)) (go ⟨Nat.zero_le _, g⟩)
    · exact w (at_step 9 (by decide)) (go ⟨g, f⟩)
  | slow a v => exact w (at_step 10 (by decide)) (slow_has.2 ⟨a, v⟩)
  | climb a i hi b d e f =>
    by_cases h5 : i = 5
    · subst h5
      have go {p : UInt8 → Bool} (hp : p (r 0x433) = true) : Has (five p) r := by
        refine (fresh_iff.2 a).app (has_cons (by rw [fc_head]; simp [VS.mem, b]) (has_cons (mem_bytes.2 ?_) (has_cons (mem_bytes.2 (by simpa using f)) (has_cons (by simp [VS.mem, e]) has_nil))))
        have d1 : 200 ≤ r 0x433 := UInt8.le_iff_toNat_le.2 (by simpa using d.1)
        have d2 : r 0x433 < 240 := UInt8.lt_iff_toNat_lt.2 (by simpa using d.2)
        simp [hp, d1, d2]
      by_cases g : r 0x433 < 216
      · exact w (at_step 17 (by decide)) (go (by simpa using g))
      · exact w (at_step 18 (by decide)) (go (by simpa using g))
    · refine w (x := (climbC i, [leptC, slowC, climbC i, climbC (i + 1)])) ?_ (climb_has.2 ⟨a, b, d, e, f⟩)
      have : i ∈ [0, 1, 2, 3, 4, 6] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, this, rfl⟩))

/-! ## His box -/

/-- What the box, made for the height he has, says of it. -/
structure Boxy (r : Ram) : Prop where
  over : r 0xB5 = 1 → (r 0xCE).toNat < 0xA6 → ∃ f ∈ farC, Has f r
  wrap : r 0xB5 = 0 → 0xE0 ≤ (r 0xCE).toNat → ∃ f ∈ farC, Has f r
  sky : (r 0xB5 = 0 ∧ (r 0xCE).toNat < 0xE0) ∨ r 0xB5 = 0xFF → Has unseenV r

/-- The tables of one area. -/
structure Tables (A : Area) : Prop where
  gaits : gaitsOk A = true
  spots : spotsOk A = true
  any : A.passOk [] spotR 0xB14F 0xB15A 0xF7 boxW [⟨[], [[]]⟩] = true
  size : (gAt A.G 0x499).sub (.set [0, 1, 2]) = true
theorem soon_tables : Tables soonS := ⟨soon_gaits, soon_spots, by native_decide, by native_decide⟩
theorem last_tables : Tables lastS := ⟨last_gaits, last_spots, by native_decide, by native_decide⟩

theorem box_out : ([0xB5, 0xCE, 0x9F, 0x433, 0x709, 0x70A].all fun a : UInt16 => decide (a < 0x800) && !inRanges boxW a) = true := by native_decide
theorem Pace.same (p : Pace r) (e : ∀ a ∈ ([0xB5, 0xCE, 0x9F, 0x433, 0x709, 0x70A] : List UInt16), r' a = r a) : Pace r' := by
  have e1 := e 0xB5 (by simp); have e2 := e 0xCE (by simp); have e3 := e 0x9F (by simp); have e4 := e 0x433 (by simp); have e5 := e 0x709 (by simp); have e6 := e 0x70A (by simp)
  cases p with
  | lept h => exact .lept (by rwa [e6])
  | new a b d g f => exact .new (by rwa [e6]) (by rwa [e5]) (by rwa [e1]) (by rwa [e2]) (by rwa [e3])
  | fall a v => exact .fall (by rwa [e5, e6]) (by rwa [e3])
  | fast a v f => exact .fast (by rwa [e5, e6]) (by rwa [e3]) (by rwa [e4])
  | slow a v => exact .slow (by rwa [e5, e6]) (by rwa [e3])
  | climb a i hi b d g f => exact .climb (by rwa [e5, e6]) i hi (by rwa [e3]) (by rwa [e4]) (by rwa [e1]) (by rwa [e2])

theorem box_run (T : Tables A) (h : At 0xB14F 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (m : A.Mem c.p.ram) :
    Thru A.spec (0xB15A :: V) c fun c' => A.Across 0xB15A 0xF7 boxW c.p.ram c' ∧ Boxy c'.p.ram := by
  have sz : c.p.ram 0x499 = 0 ∨ c.p.ram 0x499 = 1 ∨ c.p.ram 0x499 = 2 := by simpa [VS.mem] using VS.sub_sound T.size (m.glob 0x499)
  have sm {c' : Plan.Core} (q : A.Across 0xB15A 0xF7 boxW c.p.ram c') {a : UInt16} (ha : a ∈ ([0xB5, 0xCE, 0x9F, 0x433, 0x709, 0x70A] : List UInt16)) : c'.p.ram a = c.p.ram a := by
    have := List.all_eq_true.1 box_out a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact q.same a this.1 this.2
  have go {q : Play.Case} (hq : q ∈ spotCases) (k : Has q.pre c.p.ram) := Area.pass T.spots hq h hf k m
  have lt := (c.p.ram 0xCE).toNat_lt
  have hi (b : c.p.ram 0xB5 = 0) {q : Play.Case} (hq : q ∈ spotCases) (k : Has q.pre c.p.ram) (e : q.posts = farC) (hy : 0xE0 ≤ (c.p.ram 0xCE).toNat) :
      Thru A.spec (0xB15A :: V) c fun c' => A.Across 0xB15A 0xF7 boxW c.p.ram c' ∧ Boxy c'.p.ram := by
    refine (go hq k).mono fun c' ⟨q', l, hl, kl⟩ => ⟨q', ?_⟩
    have e1 := sm q' (a := 0xB5) (by simp); have e2 := sm q' (a := 0xCE) (by simp)
    rw [e] at hl
    exact ⟨fun a => absurd (e1.symm.trans a) (by rw [b]; decide), fun _ _ => ⟨l, hl, kl⟩, fun s => by
      rcases s with ⟨_, s⟩ | s
      · rw [e2] at s; omega
      · rw [e1, b] at s; exact absurd s (by decide)⟩
  have up {u : Cells} (hu : u ∈ skies) (k : Has u c.p.ram) (b : c.p.ram 0xB5 = 0 ∧ (c.p.ram 0xCE).toNat < 0xE0 ∨ c.p.ram 0xB5 = 0xFF) :
      Thru A.spec (0xB15A :: V) c fun c' => A.Across 0xB15A 0xF7 boxW c.p.ram c' ∧ Boxy c'.p.ram := by
    refine (go (q := ⟨u, [unseenV]⟩) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩))) k).mono fun c' ⟨q', l, hl, kl⟩ => ⟨q', ?_⟩
    have e1 := sm q' (a := 0xB5) (by simp); have e2 := sm q' (a := 0xCE) (by simp)
    obtain rfl := List.mem_singleton.1 hl
    refine ⟨fun a => ?_, fun a s => ?_, fun _ => kl⟩
    · rw [e1] at a; rcases b with b | b
      · rw [b.1] at a; exact absurd a (by decide)
      · rw [b] at a; exact absurd a (by decide)
    · rw [e1] at a; rw [e2] at s; rcases b with b | b
      · omega
      · rw [b] at a; exact absurd a (by decide)
  by_cases b1 : c.p.ram 0xB5 = 1
  · by_cases y : (c.p.ram 0xCE).toNat < 0xA6
    · refine (go (q := ⟨[(0xB5, .set [1]), (0xCE, bytes (· < 0xA6))], farC⟩) (by simp [spotCases])
        (has_cons (by simp [VS.mem, b1]) (has_cons (mem_bytes.2 (by simpa using UInt8.lt_iff_toNat_lt.2 y)) has_nil))).mono fun c' ⟨q, l, hl, kl⟩ => ⟨q, ?_⟩
      have e1 := (sm q (a := 0xB5) (by simp)).trans b1
      exact ⟨fun _ _ => ⟨l, hl, kl⟩, fun a => absurd (e1.symm.trans a) (by decide), fun s => by
        rcases s with ⟨s, _⟩ | s <;> exact absurd (e1.symm.trans s) (by decide)⟩
    · refine (go (q := ⟨nearC, [nearC]⟩) (by simp [spotCases])
        (has_cons (by simp [VS.mem, b1]) (has_cons (mem_bytes.2 (by simpa using UInt8.le_iff_toNat_le.2 (Nat.le_of_not_lt y))) has_nil))).mono fun c' ⟨q, _⟩ => ⟨q, ?_⟩
      have e1 := (sm q (a := 0xB5) (by simp)).trans b1; have e2 := sm q (a := 0xCE) (by simp)
      exact ⟨fun _ s => absurd (e2 ▸ s) y, fun a => absurd (e1.symm.trans a) (by decide), fun s => by
        rcases s with ⟨s, _⟩ | s <;> exact absurd (e1.symm.trans s) (by decide)⟩
  by_cases b0 : c.p.ram 0xB5 = 0
  · by_cases z : (c.p.ram 0xCE).toNat = 0
    · exact up (u := [(0xB5, .set [0]), (0xCE, .set [0])]) (by simp [skies]) (has_cons (by simp [VS.mem, b0]) (has_cons (by simp [VS.mem, nat_byte z]) has_nil)) (.inl ⟨b0, by omega⟩)
    by_cases y : (c.p.ram 0xCE).toNat < 0xE0
    · refine up (u := [(0xB5, .set [0]), (0xCE, bytes fun u => 1 ≤ u && u < 0xE0)]) (by simp [skies]) (has_cons (by simp [VS.mem, b0]) (has_cons (mem_bytes.2 ?_) has_nil)) (.inl ⟨b0, y⟩)
      have y1 : 1 ≤ c.p.ram 0xCE := UInt8.le_iff_toNat_le.2 (by simp; omega)
      have y2 : c.p.ram 0xCE < 0xE0 := UInt8.lt_iff_toNat_lt.2 (by simpa using y)
      simp [y1, y2]
    have y : 0xE0 ≤ (c.p.ram 0xCE).toNat := Nat.le_of_not_lt y
    have high (v : UInt8 × UInt8) (hv : v ∈ ([(0xE0, 0xEB), (0xEC, 0xF7), (0xF8, 0xFF)] : List (UInt8 × UInt8))) (k : v.1 ≤ c.p.ram 0xCE ∧ c.p.ram 0xCE ≤ v.2) :
        Thru A.spec (0xB15A :: V) c fun c' => A.Across 0xB15A 0xF7 boxW c.p.ram c' ∧ Boxy c'.p.ram := by
      have mk (s : Bool) (hs : Has (small s) c.p.ram) : Thru A.spec (0xB15A :: V) c fun c' => A.Across 0xB15A 0xF7 boxW c.p.ram c' ∧ Boxy c'.p.ram := by
        refine hi b0 (q := ⟨sorted ([(0xB5, .set [0]), (0xCE, bytes fun u => v.1 ≤ u && u ≤ v.2)] ++ small s), farC⟩) ?_ (Has.sort ?_) rfl y
        · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨s, by cases s <;> simp, List.mem_map.2 ⟨v, hv, rfl⟩⟩)
        · exact Has.app (has_cons (by simp [VS.mem, b0]) (has_cons (mem_bytes.2 (by simp [k.1, k.2])) has_nil)) hs
      rcases sz with s | s | s
      · exact mk true (has_cons (by simp [VS.mem, s]) has_nil)
      · exact mk false (has_cons (by simp [VS.mem, s]) has_nil)
      · exact mk false (has_cons (by simp [VS.mem, s]) has_nil)
    rcases Nat.lt_or_ge (c.p.ram 0xCE).toNat 0xEC with a | a
    · exact high (0xE0, 0xEB) (by simp) ⟨UInt8.le_iff_toNat_le.2 (by simpa using y), UInt8.le_iff_toNat_le.2 (by simp; omega)⟩
    rcases Nat.lt_or_ge (c.p.ram 0xCE).toNat 0xF8 with a' | a'
    · exact high (0xEC, 0xF7) (by simp) ⟨UInt8.le_iff_toNat_le.2 (by simpa using a), UInt8.le_iff_toNat_le.2 (by simp; omega)⟩
    · exact high (0xF8, 0xFF) (by simp) ⟨UInt8.le_iff_toNat_le.2 (by simpa using a'), UInt8.le_iff_toNat_le.2 (by simp; omega)⟩
  by_cases bF : c.p.ram 0xB5 = 0xFF
  · by_cases z : (c.p.ram 0xCE).toNat = 0
    · exact up (u := [(0xB5, .set [0xFF]), (0xCE, .set [0])]) (by simp [skies]) (has_cons (by simp [VS.mem, bF]) (has_cons (by simp [VS.mem, nat_byte z]) has_nil)) (.inr bF)
    · refine up (u := [(0xB5, .set [0xFF]), (0xCE, bytes (1 ≤ ·))]) (by simp [skies]) (has_cons (by simp [VS.mem, bF]) (has_cons (mem_bytes.2 ?_) has_nil)) (.inr bF)
      simpa using UInt8.le_iff_toNat_le.2 (show (1 : UInt8).toNat ≤ _ by simp; omega)
  · refine (Area.pass T.any (List.mem_singleton.2 rfl) h hf has_nil m).mono fun c' ⟨q, _⟩ => ⟨q, ?_⟩
    have e1 := sm q (a := 0xB5) (by simp)
    exact ⟨fun a => absurd (e1.symm.trans a) b1, fun a => absurd (e1.symm.trans a) b0, fun s => by
      rcases s with ⟨s, _⟩ | s
      · exact absurd (e1.symm.trans s) b0
      · exact absurd (e1.symm.trans s) bF⟩

/-- **His routine**: his speed's class goes on, and the box is made for the height he has now. -/
theorem table_run (T : Tables A) (h : At 0xB0E9 0xF7 c) (hf : c.p.regs.p &&& 0x3C = 0x24) (m : A.Mem c.p.ram) (e8 : c.p.ram 0x0E = 8 ∨ c.p.ram 0x0E = 0xA) (air : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2)
    (g : Pace c.p.ram) : Thru A.spec (0xB15A :: V) c fun c' => c'.p.regs.pc = 0xB15A ∧ Pace c'.p.ram ∧ Boxy c'.p.ram := by
  obtain ⟨s, hs, k⟩ := step_of g
  obtain ⟨u, hu, ku⟩ : ∃ u ∈ states, Has u c.p.ram := by
    rcases air with a | a
    · exact ⟨[(0x1D, .set [0])], by simp [states], has_cons (by simp [VS.mem, a]) has_nil⟩
    · exact ⟨[(0x1D, .set [1, 2])], by simp [states], has_cons (by simpa [VS.mem] using a) has_nil⟩
  have run := Area.pass T.gaits (q := ⟨sorted (modeAll ++ (u ++ s.1)), s.2⟩) (List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨u, hu, rfl⟩⟩) h hf
    (Has.sort (Has.app (has_cons (by simpa [VS.mem] using e8) has_nil) (ku.app k))) m
  refine (run.mono_avoid (W := 0xB15A :: V) fun a ha => List.mem_cons_of_mem _ ha).bind fun c1 ⟨q, l, hl, kl⟩ => ?_
  refine (box_run T q.here q.flags q.mem).mono fun c' ⟨q', b⟩ => ⟨q'.here.pc, (steps_good s hs l hl kl).same fun a ha => ?_, b⟩
  have := List.all_eq_true.1 box_out a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  exact q'.same a this.1 this.2

#print axioms table_run
end Smb.Level.Surface.Lanes
