import Smb.Level.Play.BounceTable

/-!
# One run of a struck block

`Life k n r`: slot `k` is at rest within `n` runs of `BlockObjectsCore`. `Area.block_run`: a run takes `Life k n` to `Life k (n - 1)`, for every `n`; it touches only its own slot's cells, it does not
make a bounce out of anything else, and only the end of a bounce sets `$3EC+k`. It holds in any area that passes the check `runsOk`. Nothing here is about one level.
-/
namespace Smb.Level.Play.Bounce
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- Slot `k` is at one of the places of `s`. -/
def Spot.At (k : Two) (s : Spot) (r : Ram) : Prop := ∀ d ∈ s.cells k, d.2.mem (r d.1) = true

def Life (k : Two) (n : Nat) (r : Ram) : Prop := r (nth 0x26 k) = 0 ∨ ∃ m, m ≤ n ∧ ∃ s ∈ spots m, s.At k r

theorem Life.mono {k : Two} {n n' : Nat} {r : Ram} (h : Life k n r) (hn : n ≤ n') : Life k n' r :=
  h.imp id fun ⟨m, a, b⟩ => ⟨m, Nat.le_trans a hn, b⟩
theorem Life.top {k : Two} {n : Nat} {r : Ram} (h : Life k n r) : Life k maxRuns r := by
  rcases h with h | ⟨m, _, s, hs, a⟩
  · exact .inl h
  · refine .inr ⟨m, ?_, s, hs, a⟩
    by_cases big : maxRuns < m
    · rw [spots_big big] at hs; cases hs
    · omega
theorem Life.zero {k : Two} {r : Ram} (h : Life k 0 r) : r (nth 0x26 k) = 0 := by
  rcases h with h | ⟨m, hm, s, hs, _⟩
  · exact h
  · obtain rfl : m = 0 := by omega
    exact absurd hs (by rw [show spots 0 = [] from rfl]; exact List.not_mem_nil)
theorem Life.congr {k : Two} {n : Nat} {r r' : Ram} (h : Life k n r) (e : ∀ a ∈ ([0x26, 0xA8, 0xBE, 0xD7, 0x43C] : List UInt16), r' (nth a k) = r (nth a k)) : Life k n r' := by
  rcases h with h | ⟨m, hm, s, hs, a⟩
  · exact .inl ((e 0x26 (by simp)).trans h)
  · refine .inr ⟨m, hm, s, hs, fun d hd => ?_⟩
    have : ∃ a ∈ ([0x26, 0xA8, 0xBE, 0xD7, 0x43C] : List UInt16), d.1 = nth a k := by
      simp only [Spot.cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Option.mem_toList, Option.map_eq_some_iff] at hd
      rcases hd with ((rfl | rfl) | ⟨_, _, rfl⟩) | (rfl | rfl)
      · exact ⟨0x26, by simp, rfl⟩
      · exact ⟨0xA8, by simp, rfl⟩
      · exact ⟨0xBE, by simp, rfl⟩
      · exact ⟨0xD7, by simp, rfl⟩
      · exact ⟨0x43C, by simp, rfl⟩
    obtain ⟨b, hb, e'⟩ := this
    have := a d hd
    rw [e'] at this ⊢; rw [e b hb]; exact this

/-! ## The cases of the check -/

/-- The first slot's turn comes behind the second one's: `$AF1C` to `$AF26` is the second slot's, `$AF26` to `$AF29` the first one's. -/
def from_ (k : Two) : UInt16 := if k = 1 then 0xAF1C else 0xAF26
def to_ (k : Two) : UInt16 := if k = 1 then 0xAF26 else 0xAF29
def xIn (k : Two) : VS := if k = 1 then .top else .set [0]
def xOut (k : Two) : VS := if k = 1 then .set [0] else .top
/-- `$08`, the slot's number, where it is needed. -/
def slotC (k : Two) : Cells := if k = 1 then [] else [(0x08, .set [0])]
/-- Behind a run `$08` is the next slot's number. -/
def nextC : Cells := [(0x08, .set [0])]
def rest0 (k : Two) : Cells := [(nth 0x26 k, .set [0])]
def byAddr (l : Cells) : Cells := l.mergeSort fun a b => a.1 ≤ b.1

def Run.case (k : Two) (j : Run) : Case where
  pre := byAddr (slotC k ++ j.spot.cells k ++ [(nth 0x41F k, .set j.fr)])
  posts := [nextC ++ (match j.to with
    | none => rest0 k
    | some t => t.cells k)]
def idleCase (k : Two) : Case := ⟨byAddr (slotC k ++ rest0 k), [nextC ++ rest0 k]⟩

/-- What a run writes: scratch, the slot's own cells and those of its second piece, its place on the screen, the sprites, the stack. -/
def coreW (k : Two) : List (UInt16 × UInt16) :=
  [(0, 8), (nth 0x26 k, nth 0x26 k), (nth 0x76 k, nth 0x76 k), (nth 0x78 k, nth 0x78 k), (nth 0x8F k, nth 0x8F k), (nth 0x91 k, nth 0x91 k),
   (nth 0xA8 k, nth 0xA8 k), (nth 0xAA k, nth 0xAA k), (nth 0xBE k, nth 0xBE k), (nth 0xC0 k, nth 0xC0 k), (nth 0xD7 k, nth 0xD7 k), (nth 0xD9 k, nth 0xD9 k),
   (0x1EC, 0x1F9), (0x200, 0x2FF), (0x3B1, 0x3B2), (0x3BC, 0x3BD), (0x3D4, 0x3D4),
   (nth 0x409 k, nth 0x409 k), (nth 0x40B k, nth 0x40B k), (nth 0x41F k, nth 0x41F k), (nth 0x421 k, nth 0x421 k), (nth 0x43C k, nth 0x43C k), (nth 0x43E k, nth 0x43E k)]
/-- The flag too, where a bounce ends. -/
def runW (k : Two) : List (UInt16 × UInt16) := (nth 0x3EC k, nth 0x3EC k) :: coreW k
def Run.writes (k : Two) (j : Run) : List (UInt16 × UInt16) := if j.to.isNone && !j.spot.st.contains 2 then runW k else coreW k

def bounceHints : String := "\ntrack 26 27\ntrack a8 a9\ntrack be bf\ntrack d7 d8\ntrack 43c 43d\ntrack 41f 420\n"

/-- The cases with at most `m` runs left, for `m` in `ms`. -/
def casesOf (k : Two) (ms : List Nat) : List (List (UInt16 × UInt16) × Case) := ms.flatMap fun m => (runs m).map fun j => (j.writes k, j.case k)
/-- Checked by running it: some of the cases. -/
def _root_.Smb.Level.Play.Area.runOk (A : Area) (hints : String) (k : Two) (cs : List (List (UInt16 × UInt16) × Case)) : Bool :=
  A.crossOk (hints ++ bounceHints) (xIn k) (xOut k) (from_ k) (to_ k) 0xF9 cs
/-- What the area must know: the fractions are multiples of 16, and a flag is 0 or 1 (for `BouncePut`). -/
def _root_.Smb.Level.Play.Area.bouncy (A : Area) : Bool :=
  ([0, 1] : List Two).all fun k => (gAt A.G (nth 0x41F k)).sub (.set sixteens) && (gAt A.G (nth 0x3EC k)).sub (.set [0, 1])

/-- All the cases, in as many parts as one likes. -/
structure _root_.Smb.Level.Play.Area.RunsBlocks (A : Area) : Prop where
  knows : A.bouncy = true
  idle : ∀ k, ∃ h, A.runOk h k [(coreW k, idleCase k)] = true
  runs : ∀ k m, m ≤ maxRuns → ∃ h ms, m ∈ ms ∧ A.runOk h k (casesOf k ms) = true

/-- A stretch of the numbers. -/
def some_ (a n : Nat) : List Nat := (List.range n).map (a + ·)

/-! ## What a run does -/

def Bouncing (k : Two) (r : Ram) : Prop := r (nth 0x26 k) = 1 ∨ r (nth 0x26 k) = 0x11

structure Ran (k : Two) (r r' : Ram) : Prop where
  life : ∀ n, Life k n r → Life k (n - 1) r'
  turn : Bouncing k r' → Bouncing k r
  flag : r' (nth 0x3EC k) = r (nth 0x3EC k) ∨ Bouncing k r
  next : r' 8 = 0

theorem least {P : Nat → Prop} : ∀ {n : Nat}, P n → ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  have go : ∀ n, (∃ m, m ≤ n ∧ P m) → ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
    intro n
    induction n with
    | zero => exact fun ⟨m, hm, p⟩ => ⟨m, p, fun j _ => by omega⟩
    | succ n ih =>
      rintro ⟨m, hm, p⟩
      by_cases h : ∃ j, j ≤ n ∧ P j
      · exact ih h
      · exact ⟨m, p, fun j q => Classical.byContradiction fun l => h ⟨j, by omega, q⟩⟩
  exact fun {n} p => go n ⟨n, Nat.le_refl n, p⟩

theorem one_mem {u v : UInt8} : (VS.set [u]).mem v = true ↔ v = u := by simp [VS.mem]
theorem set_mem {l : List UInt8} {v : UInt8} : (VS.set l).mem v = true ↔ v ∈ l := by simp [VS.mem]

theorem flag_low : ∀ k : Two, nth 0x3EC k < 0x800 := by decide
theorem flag_out : ∀ k : Two, inRanges (coreW k) (nth 0x3EC k) = false := by decide
theorem two_mem : ∀ k : Two, k ∈ ([0, 1] : List Two) := by decide
theorem two_zero : ∀ {k : Two}, k ≠ 1 → k = 0 := by decide

/-- `Spot.At`, cell by cell. -/
theorem Spot.at_iff {k : Two} {s : Spot} {r : Ram} : s.At k r ↔ r (nth 0x26 k) ∈ s.st ∧ r (nth 0xA8 k) = s.sp ∧ (∀ h ∈ s.hi, r (nth 0xBE k) = h) ∧
    r (nth 0xD7 k) ∈ s.ys ∧ r (nth 0x43C k) = s.f := by
  constructor
  · intro h
    refine ⟨set_mem.1 (h (nth 0x26 k, .set s.st) (by simp [Spot.cells])), one_mem.1 (h (nth 0xA8 k, .set [s.sp]) (by simp [Spot.cells])), fun u hu => ?_,
      set_mem.1 (h (nth 0xD7 k, .set s.ys) (by simp [Spot.cells])), one_mem.1 (h (nth 0x43C k, .set [s.f]) (by simp [Spot.cells]))⟩
    have hu : s.hi = some u := hu
    exact one_mem.1 (h (nth 0xBE k, .set [u]) (by simp [Spot.cells, hu]))
  · rintro ⟨a, b, c, d, e⟩ x hx
    simp only [Spot.cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Option.mem_toList, Option.map_eq_some_iff] at hx
    rcases hx with ((rfl | rfl) | ⟨u, hu, rfl⟩) | (rfl | rfl)
    · exact set_mem.2 a
    · exact one_mem.2 b
    · exact one_mem.2 (c u hu)
    · exact set_mem.2 d
    · exact one_mem.2 e

theorem Spot.At.sub {k : Two} {t s : Spot} {r : Ram} (h : t.At k r) (hs : t.sub s = true) : s.At k r := by
  rw [Spot.at_iff] at h ⊢
  obtain ⟨a, b, c, d, e⟩ := h
  simp only [Spot.sub, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq, Option.all_eq_true] at hs
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hs
  exact ⟨h1 _ a, b.trans h2, fun u hu => c u (h3 u hu), h4 _ d, e.trans h5⟩

theorem byAddr_mem {l : Cells} {d : UInt16 × VS} : d ∈ byAddr l ↔ d ∈ l := List.mem_mergeSort

theorem step_table {m : Nat} (hm : m ≤ maxRuns) : (∀ s ∈ spots m, ∀ y ∈ s.ys, ∀ u ∈ sixteens, ∃ j ∈ runs m, ({ s with ys := [y] } : Spot).sub j.spot = true ∧ u ∈ j.fr) ∧
    ∀ j ∈ runs m, (j.spot.st = [1, 0x11] ∨ j.spot.st = [2, 0x12]) ∧ ∀ t ∈ j.to, (∃ s ∈ spots (m - 1), t.sub s = true) ∧ (t.st = [2] ∨ t.st = [1] ∧ j.spot.st.contains 2 = false) := by
  have h := tables_ok
  unfold tablesOk at h
  have h := List.all_eq_true.1 h m (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, Option.all_eq_true, Bool.not_eq_true', List.mem_filter] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun s hs y hy u hu => ?_, fun j hj => ⟨(h2 j hj).1, fun t ht => (h2 j hj).2 t ht⟩⟩
  obtain ⟨j, ⟨hj, a, b⟩, c⟩ := h1 s hs u hu y hy
  refine ⟨j, hj, ?_, by simpa using b⟩
  simp only [Spot.sub, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at a ⊢
  exact ⟨⟨a.1, by simpa using c⟩, a.2⟩

/-- **One run of `BlockObjectsCore`.** -/
theorem _root_.Smb.Level.Play.Area.block_run {A : Area} (R : A.RunsBlocks) {k : Two} {n : Nat} {c : Plan.Core} (h : At (from_ k) 0xF9 c) (hf : c.p.regs.p &&& 0x3C = 0x24)
    (hx : (xIn k).mem c.p.regs.x = true) (h8 : k = 0 → c.p.ram 8 = 0) (mem : A.Mem c.p.ram) (l : Life k n c.p.ram) :
    Thru A.spec V c fun c' => A.Across (to_ k) 0xF9 (runW k) c.p.ram c' ∧ (xOut k).mem c'.p.regs.x = true ∧ Ran k c.p.ram c'.p.ram := by
  have kn := List.all_eq_true.1 R.knows k (two_mem k)
  simp only [Bool.and_eq_true] at kn
  have hfr : c.p.ram (nth 0x41F k) ∈ sixteens := set_mem.1 (VS.sub_sound kn.1 (mem.glob _))
  have slot : ∀ d ∈ slotC k, d.2.mem (c.p.ram d.1) = true := fun d hd => by
    unfold slotC at hd
    split at hd
    · cases hd
    · rename_i n1
      rw [List.mem_singleton.1 hd]
      exact one_mem.2 (h8 (two_zero n1))
  have wide {c' : Plan.Core} (a : A.Across (to_ k) 0xF9 (coreW k) c.p.ram c') : A.Across (to_ k) 0xF9 (runW k) c.p.ram c' :=
    ⟨a.here, a.flags, a.mem, fun i hi h => a.same i hi (by simp only [runW, inRanges, List.any_cons, Bool.or_eq_false_iff] at h ⊢; exact h.2)⟩
  have own {c' : Plan.Core} (a : A.Across (to_ k) 0xF9 (coreW k) c.p.ram c') : c'.p.ram (nth 0x3EC k) = c.p.ram (nth 0x3EC k) :=
    a.same _ (flag_low k) (flag_out k)
  by_cases z : c.p.ram (nth 0x26 k) = 0
  · obtain ⟨hh, ok⟩ := R.idle k
    refine (Area.cross ok (List.mem_singleton.2 rfl) h hf hx (fun d hd => ?_) mem).mono ?_
    · rcases List.mem_append.1 (byAddr_mem.1 hd) with hd | hd
      · exact slot d hd
      · rw [List.mem_singleton.1 hd]; exact one_mem.2 z
    · rintro c' ⟨a, x, q, hq, post⟩
      obtain rfl := List.mem_singleton.1 hq
      have z' : c'.p.ram (nth 0x26 k) = 0 := one_mem.1 (post (nth 0x26 k, .set [0]) (by simp [rest0]))
      refine ⟨wide a, x, fun _ _ => .inl z', fun b => ?_, .inl (own a), one_mem.1 (post (8, .set [0]) (by simp [nextC]))⟩
      rcases b with b | b <;> rw [z'] at b <;> exact absurd b (by decide)
  · obtain ⟨m0, hm0⟩ := l.resolve_left z
    obtain ⟨m, ⟨s, hs, at_⟩, small⟩ := least (P := fun m => ∃ s ∈ spots m, s.At k c.p.ram) hm0.2
    have hm : m ≤ maxRuns := Classical.byContradiction fun big => by rw [spots_big (by omega)] at hs; cases hs
    have at' := Spot.at_iff.1 at_
    obtain ⟨j, hj, sub, fr⟩ := (step_table hm).1 s hs _ at'.2.2.2.1 _ hfr
    obtain ⟨two, goes⟩ := (step_table hm).2 j hj
    have atj : j.spot.At k c.p.ram := Spot.At.sub (t := { s with ys := [c.p.ram (nth 0xD7 k)] }) (Spot.at_iff.2 ⟨at'.1, at'.2.1, at'.2.2.1, List.mem_singleton.2 rfl, at'.2.2.2.2⟩) sub
    have bounce (e : j.spot.st.contains 2 = false) : Bouncing k c.p.ram := by
      have w := (Spot.at_iff.1 atj).1
      rcases two with t | t
      · rw [t] at w; simpa [Bouncing] using w
      · rw [t] at e; exact absurd e (by decide)
    have lives {r' : Ram} (d : Life k (m - 1) r') (n : Nat) (l : Life k n c.p.ram) : Life k (n - 1) r' := by
      obtain ⟨m1, h1, h2⟩ := l.resolve_left z
      have := small m1 h2
      exact d.mono (by omega)
    obtain ⟨hh, ms, hms, ok⟩ := R.runs k m hm
    refine (Area.cross ok (q := j.case k) (List.mem_flatMap.2 ⟨m, hms, List.mem_map.2 ⟨j, hj, rfl⟩⟩) h hf hx (fun d hd => ?_) mem).mono ?_
    · rcases List.mem_append.1 (byAddr_mem.1 hd) with hd | hd
      · rcases List.mem_append.1 hd with hd | hd
        · exact slot d hd
        · exact atj d hd
      · rw [List.mem_singleton.1 hd]; exact set_mem.2 fr
    · rintro c' ⟨a, x, q, hq, post⟩
      obtain rfl := List.mem_singleton.1 hq
      have next : c'.p.ram 8 = 0 := one_mem.1 (post (8, .set [0]) (by simp [nextC]))
      have post := fun d hd => post d (List.mem_append_right _ hd)
      cases e : j.to with
      | none =>
        rw [e] at post
        have z' : c'.p.ram (nth 0x26 k) = 0 := one_mem.1 (post (nth 0x26 k, .set [0]) (by simp [rest0]))
        have wd : A.Across (to_ k) 0xF9 (runW k) c.p.ram c' := by
          unfold Run.writes at a; split at a
          · exact a
          · exact wide a
        refine ⟨wd, x, fun _ _ => .inl z', fun b => ?_, ?_, next⟩
        · rcases b with b | b <;> rw [z'] at b <;> exact absurd b (by decide)
        · cases t : j.spot.st.contains 2 with
          | false => exact .inr (bounce t)
          | true => unfold Run.writes at a; rw [e, t] at a; exact .inl (own a)
      | some t =>
        rw [e] at post
        have att : t.At k c'.p.ram := fun d hd => post d hd
        have a : A.Across (to_ k) 0xF9 (coreW k) c.p.ram c' := by unfold Run.writes at a; rw [e] at a; exact a
        obtain ⟨⟨s', hs', sub'⟩, st⟩ := goes t e
        refine ⟨wide a, x, lives (.inr ⟨m - 1, Nat.le_refl _, s', hs', att.sub sub'⟩), fun b => ?_, .inl (own a), next⟩
        rcases st with st | ⟨_, st⟩
        · have w := (Spot.at_iff.1 att).1
          rw [st] at w
          rcases b with b | b <;> rw [b] at w <;> exact absurd w (by decide)
        · exact bounce st

#print axioms Area.block_run
end Smb.Level.Play.Bounce
