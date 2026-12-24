import Smb.Level.Surface.UnitGraph
import Smb.Level.Play.EndingPace
import Smb.Level.Play.EndingPhaseCuts

/-!
# How 1943 comes together, from pixel 3155 on

`bound_1943_of_ways` is the whole bound from four things that are not proved here. All of them count in moves `n` of `$77F`, with `E` charges or more that did not move it.

| | from | to | moves | what it says of the digits |
|---|---|---|---:|---|
| `ToGrab` | `Short1` and `Placed` | behind the frame of the grab, `Onto` | 9 | what is left of the timer at the START of that frame, and the frame leaves them alone (`Gripped`) |
| `ToDoor` | `Onto` | `Door`: `$0E` = 5, `$746` still 0 | 125 | they stand still |
| `Beats` | `Door` | the end | | a frame moves `$77F`, or it is paused |
| `way` | boot | `Short1` and `Placed` | | `small_way` has it without `Placed` |

`Placed` and `Onto` are parameters, classes with the clock: what is known of his place, speed, height, the map and the enemies. `Short1` alone says nothing of his place, so `ToGrab` is
false with `Placed` = `True`.

The numbers, with equality for the recorded run: `n` + count is at least 1235 + 370 = 1605 at the start of the grab's frame (`units`), 1606 behind it, and 1606 + 125 = 1731
at `Door`, the first state whose frame may count `$746` up. From there `Metered 1731`, and `19 + endMove 1731 = 1910` (1731 + 34 = 1765, rounded up to 85 * 21 = 1785,
and 106 + 19). One less gives 1889 (`end_1889`), the bound 1922.
-/
namespace Smb.Level.Surface.Unit
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface
open Smb.Bound.Sweep (Aligned)

theorem end_1910 : 19 + endMove 1731 = 1910 := rfl
theorem end_1889 : 19 + endMove 1730 = 1889 := rfl

/-! ## What the two legs say -/

/-- Behind the frame of the grab, 9 moves or more after move `N`: `left + n` was at least `M` at the start of that frame, and the frame left the digits alone. -/
def Gripped (N E M q : Nat) (r : Ram) : Prop := ∃ n, N + 9 ≤ n ∧ n + E ≤ q ∧ r 0x77F = phase n ∧ M + 1 ≤ 24 * count r + 24 + n

/-- **The frame of the grab.** Eight moves or more are gone at its start; it moves `$77F` and leaves the digits alone. -/
theorem Gripped.of_start {N E M q : Nat} {r r' : Ram} (h : Tied (N + 8) E M q r) (clock : r 0x787 ≤ 0x18) (moved : r' 0x77F = phaseDown (r 0x77F))
    (digits : count r' = count r) : Gripped N E M (q + 1) r' := by
  obtain ⟨n, h1, h2, h3, h4⟩ := h
  have k := UInt8.le_iff_toNat_le.1 clock
  simp only [show (0x18 : UInt8).toNat = 24 from rfl] at k
  unfold Play.left at h4
  exact ⟨n + 1, by omega, by omega, by rw [moved, h3]; rfl, by omega⟩

/-- **(a) From pixel 3155 to behind the frame of the grab.** -/
def ToGrab (b : Nat) (Placed Onto : Cls) : Prop := ∀ N E M, Leg oneOne 1910
  (fun q c => Short1 q c ∧ Placed q c ∧ Tied N E M q c.p.ram) fun q c => Onto q c ∧ Gripped N E M q c.p.ram ∨ Aside b q c

/-- He walks to the castle, and `$746` is still 0. `$747` may still run (hurt just before the grab). -/
structure Walks (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  up : c.p.ram 0x759 = 0
  walks : c.p.ram 0x0E = 5
  untouched : Untouched c.p.ram

/-- `Walks` with `$747` = 0. The fields are written out, so that `Door` keeps its constructor. -/
structure Door (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  up : c.p.ram 0x759 = 0
  walks : c.p.ram 0x0E = 5
  free : c.p.ram 0x747 = 0
  untouched : Untouched c.p.ram

theorem Door.toWalks {c : Plan.Core} (d : Door c) : Walks c := ⟨d.entry, d.aligned, d.up, d.walks, d.untouched⟩
theorem Walks.door {c : Plan.Core} (d : Walks c) (free : c.p.ram 0x747 = 0) : Door c := ⟨d.entry, d.aligned, d.up, d.walks, free, d.untouched⟩

/-- **(b) From behind the frame of the grab to the first frame in which `$746` can leave 0**: 125 moves, 126 with the frame of the grab. If he still slides
then (`$0E` = 4), the leg goes on until he walks. -/
def ToDoor (b : Nat) (Onto : Cls) : Prop := ∀ N E k, Leg oneOne 1910
  (fun q c => Onto q c ∧ k ≤ count c.p.ram ∧ Phased N E q c.p.ram) fun q c => Door c ∧ k ≤ count c.p.ram ∧ Phased (N + 125) E q c.p.ram ∨ Aside b q c

/-- **Once he has arrived a frame moves `$77F`, or it leaves the ending's cells alone.** This is `arrived_ticks` of `Play/EndingTicks.lean`, with its conditions read off `Metered`. -/
def Beats (M : Nat) : Prop := ∀ n c, Metered M n c → Busy c.p.ram → c.p.ram 0x747 = 0 → c.p.ram 0x77F = phase n → ∀ m c', Tick oneOne c m c' →
  Entry passing.Between c' → c'.p.ram 0x747 = 0 ∧ Busy c'.p.ram ∧ ((∀ a ∈ meterCells, c'.p.ram a = c.p.ram a) ∨ c'.p.ram 0x77F = phaseDown (c.p.ram 0x77F))

/-! ## The end, from `Door` -/

/-- He has arrived, 19 charges or more without a move. -/
def Beating (M q : Nat) (c : Plan.Core) : Prop := c.p.ram 0x747 = 0 ∧ Busy c.p.ram ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ Metered M n c

private theorem meter_task {M n : Nat} {r : Ram} (s : Meter M n r) : r 0x746 ∈ ([0, 1, 2, 3, 4] : List UInt8) := by
  have one {k : Slot} {d : EndKind} {S : List UInt8} (h : Fit (before k d S) r) (hS : ∀ u ∈ S, u ∈ ([0, 1, 2, 3, 4] : List UInt8)) : r 0x746 ∈ ([0, 1, 2, 3, 4] : List UInt8) :=
    hS _ (tail_of_before h).2.2.2.2.1
  have two {C B : Cells} {S : List UInt8} (h : Fit (C ++ [(0x746, .set S)] ++ B) r) (hS : ∀ u ∈ S, u ∈ ([0, 1, 2, 3, 4] : List UInt8)) : r 0x746 ∈ ([0, 1, 2, 3, 4] : List UInt8) :=
    hS _ (by simpa [VS.mem] using h.left.right _ (List.mem_singleton.2 rfl))
  rcases s with h | h | h | ⟨k, h, _⟩ | ⟨k, h, _⟩ | ⟨k, h, _, _⟩ | ⟨k, h, _, _, _⟩ | ⟨k, h, _, _⟩
  · exact two h (by decide)
  · exact two h (by decide)
  · exact two h (by decide)
  · exact one h (by decide)
  · exact one h (by decide)
  · exact one h (by decide)
  · exact one h (by decide)
  · exact one h (by decide)

private theorem meter_slots {M n : Nat} {r : Ram} (s : Meter M n r) (two : r 0x746 = 2) :
    Fit (allTame ++ castle) r ∨ ∃ k, Fit (Play.others k ++ castle ++ [(idOf k, .set [0x31]), (onOf k, .set [1])]) r := by
  have one {k : Slot} {d : EndKind} {S : List UInt8} (h : Fit (before k d S) r) :
      Fit (allTame ++ castle) r ∨ ∃ k, Fit (Play.others k ++ castle ++ [(idOf k, .set [0x31]), (onOf k, .set [1])]) r :=
    have t := tail_of_before h
    .inr ⟨k, (t.1.append t.2.1).append (.cons (by simp [VS.mem, t.2.2.1]) (.cons (by simp [VS.mem, t.2.2.2.1]) .nil))⟩
  have no {C B : Cells} {S : List UInt8} (h : Fit (C ++ [(0x746, .set S)] ++ B) r) (hS : (2 : UInt8) ∉ S) :
      Fit (allTame ++ castle) r ∨ ∃ k, Fit (Play.others k ++ castle ++ [(idOf k, .set [0x31]), (onOf k, .set [1])]) r :=
    absurd (by simpa [VS.mem, two] using h.left.right _ (List.mem_singleton.2 rfl)) hS
  rcases s with h | h | h | ⟨k, h, _⟩ | ⟨k, h, _⟩ | ⟨k, h, _, _⟩ | ⟨k, h, _, _, _⟩ | ⟨k, h, _, _⟩
  · exact no h (by decide)
  · exact no h (by decide)
  · exact .inl h.left.left
  all_goals exact one h

/-- **`Beats` from `arrived_ticks`**, whose statement is the hypothesis, with `Rested`, `Clicked` and `starred` written out. -/
theorem beats_of_ticks {M : Nat} (ticks : ∀ {c : Plan.Core}, Entry passing.Between c → Busy c.p.ram → c.p.ram 0x746 ∈ ([0, 1, 2, 3, 4] : List UInt8) → c.p.ram 0x747 = 0 →
    c.p.ram 0x77F ≤ 0x14 → (c.p.ram 0x746 = 2 → Fit (allTame ++ castle) c.p.ram ∨ ∃ k, Fit (Play.others k ++ castle ++ [(idOf k, .set [0x31]), (onOf k, .set [1])]) c.p.ram) → Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' →
      n = 1 ∧ (Entry passing.Between c' ∧ c'.p.ram 0x747 = 0 ∧ Busy c'.p.ram ∧ ((∀ a ∈ ruhe, c'.p.ram a = c.p.ram a) ∨
        c'.p.ram 0x77F = phaseDown (c.p.ram 0x77F) ∧ c'.p.ram 0x09 = c.p.ram 0x09 + 1) ∨ Entry passing.Off c')) : Beats M := by
  intro n c P b h7 hp m c' t e'
  rcases ((ticks P.entry b (meter_task P.stage) h7 (hp ▸ phase_le n) (meter_slots P.stage)).2 m c' t).2 with ⟨_, z, b', s⟩ | o
  · exact ⟨z, b', s.imp (fun s a ha => s a (by revert a; decide)) (·.1)⟩
  · exact (o.ram.not_play e'.ram).elim

theorem beating_bides {M : Nat} (K : Beats M) : Bides (19 + endMove M) (Beating M) where
  entry h := h.2.2.choose_spec.2.2.entry
  task h := meter_task h.2.2.choose_spec.2.2.stage
  next := by
    rintro q c hq ⟨h7, b, n, hn, hp, P⟩
    have x := ending_checked.meter P
    refine ⟨x.1, fun m c' t => ?_⟩
    obtain ⟨m1, ⟨go, e'⟩ | o⟩ := x.2 m c' t
    · obtain ⟨z, b', s⟩ := K n c P b h7 hp m c' t e'
      refine ⟨m1, .inl ⟨fun lt => ⟨z, b', ?_⟩, e'⟩⟩
      rcases s with s | s
      · exact ⟨n, by omega, (s _ (by decide)).trans hp, P.rest e' s⟩
      · have ph : c'.p.ram 0x77F = phase (n + 1) := by rw [s, hp]; rfl
        exact ⟨n + 1, by omega, ph, go (by omega) ph⟩
    · exact ⟨m1, .inr o⟩

/-- `$746` is still 0, so nothing of the ending has happened. -/
theorem Door.meter {M n : Nat} {c : Plan.Core} (d : Door c) (total : M ≤ n + count c.p.ram) : Metered M n c := by
  have b : Busy c.p.ram := .inl d.walks
  have u := d.untouched
  refine ⟨Area.ending_entry last_fits d.entry u.timer.toTimed, fun h => absurd b h, total, ?_⟩
  rcases u.slots with h | ⟨k, h⟩
  · refine .idle (Fit.append (Fit.append ?_ (.cons (by simp [VS.mem, u.task]) .nil)) (busy_fit b))
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    exact h j
  · refine .digit k (before_of ?_ ?_ h.star h.on (by simp [u.task]) (busy_fit b)) h.top
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact h.others j (by simpa using (List.mem_filter.1 hj).2)
    · obtain ⟨a, b, c⟩ := h.castle
      exact .cons (by simp [VS.mem, a]) (.cons (by simp [VS.mem, b]) (.cons (by simpa [VS.mem] using c) .nil))

/-- **From `Door` with 1731 moves and units** the level is not left before charge 1910, unless he dies. -/
theorem door_leg {b : Nat} (K : Beats 1731) : Leg oneOne 1910
    (fun q c => 1246 ≤ q ∧ Door c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1731 ≤ n + count c.p.ram) (Aside b) := by
  have B : Bides 1910 (Beating 1731) := beating_bides K
  refine Leg.of_inv (fun q c => 1246 ≤ q ∧ ClosingOf 9900 (Beating 1731) q c) (fun q c ⟨hq, d, n, h1, h2, h3⟩ => ?_)
    (fun q c hq h => (B.next hq h.2.ending).1) fun q c n c' hq ⟨lo, h⟩ t lt => ?_
  · have b : Busy c.p.ram := .inl d.walks
    exact ⟨hq, d.entry, d.aligned, d.up, by rw [d.walks]; decide, ⟨d.free, b, n, h1, h2, d.meter h3⟩, fun x => absurd b x⟩
  · obtain rfl : n = 1 := ((B.next hq h.ending).2 n c' t).1
    rcases ((h.next (by decide) B (by decide) lt).2 1 c' t).2 with x | p | ⟨s, u, l⟩
    · exact .inl ⟨by omega, x⟩
    · exact .inr ⟨.dead, by simp, by show 163 ≤ q + 1; omega, ⟨p.entry, p.aligned, p.engine, p.up⟩, .inr (by omega)⟩
    · exact .inr ⟨.sink, by simp, .inl ⟨by omega, by omega⟩, s, u.timer⟩

/-! ## The composition -/

/-- **From pixel 3155 to charge 1910.** -/
theorem last_stretch {b : Nat} {Placed Onto : Cls} (G : ToGrab b Placed Onto) (D : ToDoor b Onto) (K : Beats 1731) :
    Leg oneOne 1910 (fun q c => Short1 q c ∧ Placed q c) (Aside b) := by
  -- behind the grab: 1236 moves, and one unit more than `units` has at the start of its frame
  let Held (q : Nat) (c : Plan.Core) : Prop := 1246 ≤ q ∧ Onto q c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1606 ≤ n + count c.p.ram
  refine Leg.comp (B := Held) ?_ ?_
  · rintro q₀ c₀ ⟨s, p⟩
    obtain ⟨n, n1, n2, n3, n4⟩ := s.2.2.2.2.2.2.2.2.1
    refine ((G n (q₀ - n) (left c₀.p.ram + n)).since (start := 1246)).mono (fun _ _ h => h) (fun q c _ ⟨lo, h⟩ => h.imp ?_ id) q₀ c₀
      ⟨s.1, s, p, n, Nat.le_refl _, by omega, n3, Nat.le_refl _⟩
    rintro ⟨o, m, m1, m2, m3, m4⟩
    exact ⟨lo, o, m, by omega, m3, by omega⟩
  · refine Leg.comp (B := fun q c => 1246 ≤ q ∧ Door c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1731 ≤ n + count c.p.ram) ?_ (door_leg K)
    rintro q₀ c₀ ⟨lo, o, n, n1, n2, n3⟩
    refine ((D n 19 (count c₀.p.ram)).since (start := 1246)).mono (fun _ _ h => h) (fun q c _ ⟨lo, h⟩ => h.imp ?_ id) q₀ c₀
      ⟨lo, o, Nat.le_refl _, n, Nat.le_refl _, n1, n2⟩
    rintro ⟨d, k, m, m1, m2, m3⟩
    exact ⟨lo, d, m, m2, m3, by omega⟩

/-- `bound_of_ways` with a leg in place of an invariant of the ending, and with more known of him at pixel 3155. -/
theorem bound_of_legs {b T : Nat} {ι : Type} (A : ι → Cls) {S : Cls} (way : Leg oneOne T (fun q c => q = 0 ∧ Boot.Start c) fun q c => S q c ∨ Aside b q c)
    (stretch : Leg oneOne T S (Aside b)) (aside : ∀ q c, Aside b q c → ∃ i, A i q c) (legs : ∀ i, Leg oneOne T (A i) fun q c => ∃ j, A j q c) :
    oneOne.Bound (32 + T + 1) := by
  let N : Option ι → Cls := fun i => i.elim (fun q c => q = 0 ∧ Boot.Start c) A
  have some {q : Nat} {c : Plan.Core} (h : ∃ i, A i q c) : ∃ j, N j q c := h.elim fun i h => ⟨.some i, h⟩
  refine bound_of_graph oneOne T N (fun c h => ⟨.none, rfl, h⟩) fun i => ?_
  match i with
  | .none => exact (way.comp stretch).mono (fun _ _ h => h) fun q c _ h => some (aside q c h)
  | .some i => exact (legs i).mono (fun _ _ h => h) fun _ _ _ h => some h

/-- **1943 frames**, from small Mario's way with his place, the way to the grab, the walk, the beat of the ending, and a graph of the other ways. -/
theorem bound_1943_of_ways {b : Nat} {ι : Type} (A : ι → Cls) {Placed Onto : Cls}
    (way : Leg oneOne 1910 (fun q c => q = 0 ∧ Boot.Start c) fun q c => Short1 q c ∧ Placed q c ∨ Aside b q c)
    (G : ToGrab b Placed Onto) (D : ToDoor b Onto) (K : Beats 1731)
    (aside : ∀ q c, Aside b q c → ∃ i, A i q c) (legs : ∀ i, Leg oneOne 1910 (A i) fun q c => ∃ j, A j q c) : Plan.CpuCleanBound 1943 :=
  (bound_oneOne 1943).1 (bound_of_legs A way (last_stretch G D K) aside legs)

#print axioms beats_of_ticks
#print axioms last_stretch
#print axioms bound_1943_of_ways
end Smb.Level.Surface.Unit
