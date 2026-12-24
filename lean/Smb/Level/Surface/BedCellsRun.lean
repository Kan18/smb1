import Smb.Level.Surface.BedCellsHolds
import Smb.Level.Surface.BedCellsWalkHead
import Smb.Level.Surface.BedCellsWalkTail
import Smb.Level.Surface.BedCellsWalkGate
import Smb.Level.Surface.BedCellsSoonHead
import Smb.Level.Surface.BedCellsSoonTail
import Smb.Level.Surface.BedCellsSoonGate
import Smb.Level.Surface.BedCellsLastHead
import Smb.Level.Surface.BedCellsLastTail
import Smb.Level.Surface.BedCellsLastGate
import Smb.Level.Surface.BedRun

/-!
# The cells around the pole are carried from the exit pipe on

* `Ride.celled`, `Stage.celled`: a frame from normal control keeps `Celled`, in both stages, paused or not, however it ends, if he is `Poised` before it.
* `Bed.counted_cells`: `Charts` and `Celled` carried together with a class that gives `Poised`, and whose own steps may use them.
* `Mapping.there`: once he is at pixel 3089 the whole map around the pole (`Base`) is there.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.Opening33 (X)
open Smb.Bound.SpeedLink (HC hc)

namespace Bed
theorem cellWalk_alt : cellWalk.Alt cellWalkKit heights := ⟨cellWalk_start, cellWalk_gate, Area.routine cellWalk_loader, cellWalk_low, cellWalk_tail, cellWalk_head⟩
theorem cellSoon_alt : cellSoon.Alt cellSoonKit heights := ⟨cellSoon_start, cellSoon_gate, Loads.spec cellSoon_loads cellSoon_size, cellSoon_low, cellSoon_tail, cellSoon_head⟩
theorem cellLast_alt : cellLast.Alt cellLastKit heights := ⟨cellLast_start, cellLast_gate, Loads.spec cellLast_loads cellLast_size, cellLast_low, cellLast_tail, cellLast_head⟩
end Bed

variable {F : Nat → X → Nat → Prop} {N n b l : Nat} {c : Plan.Core} {r : Ram}

/-- Short of pixel 3155 he has the screen's edge left of him. -/
theorem screen_short (R : Runner 3155 N F) (hn : n < N) (h : Unjolted F n r) : Scroll.screen r < 3155 := by
  have a := R.short (Nat.le_of_lt hn) (h.run _ (.inl rfl))
  have := screen_pace r
  omega

theorem walk_celled (R : Runner 3155 N F) (hn : n < N) (he : Entry Due.dryWalk.Between c) (h : Unjolted F n c.p.ram)
    (T : Truck True Due.dryWalk.listEnd b 0 l c.p.ram) (hb : b + 3 ≤ 3069) (hl : l + 3 < 0xFF00) (d : Celled c.p.ram) (p : Poised c.p.ram) :
    ∀ m c', Tick oneOne c m c' → m = 1 ∧ Celled c'.p.ram := by
  have far := (T.load trivial).2
  have W : Bed.walkSheet.Holds c.p.ram := by
    rcases d with ⟨e, i, hi, k⟩ | ⟨e, i, hi, k⟩
    · have q := (Bed.placed_end (List.all_eq_true.1 Bed.soon_placed i hi) k).1
      have hi : 0 ≤ i ∧ i ≤ 84 := Bed.Sheet.mem_calls.1 hi
      have := (Bed.end_facts (i := i) (by omega)).2.2.2.1
      exact Bed.turned (List.all_eq_true.1 Bed.soon_walk i (List.mem_range.2 (by omega))) he.ram.mem.glob e k
    · have q := (Bed.placed_end (List.all_eq_true.1 Bed.last_placed i hi) k).1
      have hi : 73 ≤ i ∧ i ≤ 156 := Bed.Sheet.mem_calls.1 hi
      have := (Bed.end_facts (i := i) (by omega)).2.2.2.2.2
      omega
  have E := Bed.sheet_entry Bed.sheet_walk he W
  have x := Bed.cellWalk_alt.frame R hn E h (by rw [Bed.cellWalk_end, ← Due.dryWalk_end]; exact T) (fun _ => hb) hl
    (p.ahead h.hale h.engine h.size (Bed.cellWalkKit.dry _ E.ram.mem) (T.world (by omega)))
  rw [Bed.cellWalk_spec] at x
  refine fun m c' t => ⟨(x.2 m c' t).1, ?_⟩
  obtain ⟨_, e, i, hi, k⟩ := (Bed.sheet_mem Bed.sheet_walk).1 (x.2 m c' t).2
  have hi : 0 ≤ i ∧ i ≤ 32 := Bed.Sheet.mem_calls.1 hi
  exact .inl (Bed.turned (List.all_eq_true.1 Bed.walk_soon i (List.mem_range.2 (by omega))) (fun _ => rfl) e k)

theorem soon_celled (R : Runner 3155 N F) (hn : n < N) (he : Entry Due.dryNear.Between c) (h : Unjolted F n c.p.ram)
    (low : 2683 ≤ Scroll.screen c.p.ram) (high : Scroll.screen c.p.ram ≤ l) (hl : l + 3 < 0xFF00) (d : Bed.soonSheet.Holds c.p.ram) (g : Keel 0 c.p.ram)
    (fin : c.p.ram 0x72C ≠ 0xFF) (far : ahead c.p.ram ≤ 3276) (p : Poised c.p.ram) :
    ∀ m c', Tick oneOne c m c' → m = 1 ∧ Celled c'.p.ram := by
  have E := Bed.sheet_entry Bed.sheet_soon he d
  have T : Truck True Bed.cellSoon.listEnd 3276 2683 l c.p.ram := ⟨fun _ => ⟨by rw [Bed.cellSoon_end]; exact fin, far⟩, fun _ => Nat.le_of_eq g.gap, low, high⟩
  have x := Bed.cellSoon_alt.frame R hn E h T (fun _ => by decide) hl (p.ahead h.hale h.engine h.size (Bed.cellSoonKit.dry _ E.ram.mem) (T.world (by omega)))
  rw [Bed.cellSoon_spec] at x
  exact fun m c' t => ⟨(x.2 m c' t).1, .inl ((Bed.sheet_mem Bed.sheet_soon).1 (x.2 m c' t).2).2⟩

theorem last_celled (R : Runner 3155 N F) (hn : n < N) (he : Entry Due.dryNear.Between c) (h : Unjolted F n c.p.ram)
    (low : 2880 ≤ Scroll.screen c.p.ram) (high : Scroll.screen c.p.ram ≤ l) (hl : l + 3 < 0xFF00) (d : Bed.lastSheet.Holds c.p.ram) (g : Keel 0 c.p.ram)
    (fin : c.p.ram 0x72C ≠ 0xFF) (p : Poised c.p.ram) :
    ∀ m c', Tick oneOne c m c' → m = 1 ∧ Celled c'.p.ram := by
  have E := Bed.sheet_entry Bed.sheet_last he d
  have far : ahead c.p.ram ≤ 3564 := by have := g.gap; have := screen_short R hn h; omega
  have T : Truck True Bed.cellLast.listEnd 3564 2880 l c.p.ram := ⟨fun _ => ⟨by rw [Bed.cellLast_end]; exact fin, far⟩, fun _ => Nat.le_of_eq g.gap, low, high⟩
  have x := Bed.cellLast_alt.frame R hn E h T (fun _ => by decide) hl (p.ahead h.hale h.engine h.size (Bed.cellLastKit.dry _ E.ram.mem) (T.world (by omega)))
  rw [Bed.cellLast_spec] at x
  exact fun m c' t => ⟨(x.2 m c' t).1, .inr ((Bed.sheet_mem Bed.sheet_last).1 (x.2 m c' t).2).2⟩

/-- **The frames with the pole loaded**: up to call 72 in `cellSoon`, behind it in `cellLast`. -/
theorem near_celled (R : Runner 3155 N F) (hn : n < N) (he : Entry Due.dryNear.Between c) (h : Unjolted F n c.p.ram)
    (low : 2683 ≤ Scroll.screen c.p.ram) (high : Scroll.screen c.p.ram ≤ l) (hl : l + 3 < 0xFF00) (d : Celled c.p.ram) (g : Keel 0 c.p.ram) (p : Poised c.p.ram) :
    ∀ m c', Tick oneOne c m c' → m = 1 ∧ Celled c'.p.ram := by
  have gap := g.gap
  have few := g.scrolled (by decide)
  rcases d with ⟨e, i, hi, k⟩ | ⟨e, i, hi, k⟩
  · obtain ⟨q, _, q2⟩ := Bed.placed_end (List.all_eq_true.1 Bed.soon_placed i hi) k
    have hj : 0 ≤ i ∧ i ≤ 84 := Bed.Sheet.mem_calls.1 hi
    obtain ⟨_, f, _, _, f1, f2⟩ := Bed.end_facts (i := i) (by omega)
    by_cases s : i < 73
    · exact soon_celled R hn he h low high hl ⟨e, i, hi, k⟩ g (by rw [q2]; exact f) (by omega) p
    · have t := List.all_eq_true.1 Bed.soon_last i (List.mem_range.2 (by omega))
      simp only [s, decide_false, Bool.false_or] at t
      exact last_celled R hn he h (by omega) high hl (Bed.turned t (fun _ => rfl) e k) g (by rw [q2]; exact f) p
  · obtain ⟨q, _, q2⟩ := Bed.placed_end (List.all_eq_true.1 Bed.last_placed i hi) k
    have hj : 73 ≤ i ∧ i ≤ 156 := Bed.Sheet.mem_calls.1 hi
    obtain ⟨_, f, _, _, f1, f2⟩ := Bed.end_facts (i := i) (by omega)
    exact last_celled R hn he h (by omega) high hl ⟨e, i, hi, k⟩ g (by rw [q2]; exact f) p

/-- **From normal control a frame keeps the cells**, in both stages, if he is `Poised` before it. -/
theorem Ride.celled (R : Runner 3155 N F) (hn : n < N) (hl : l + 3 < 0xFF00) (h : Ride (Unjolted F n) l c) (g : Timely c.p.ram) (d : Celled c.p.ram)
    (p : Poised c.p.ram) : ∀ m c', Tick oneOne c m c' → Celled c'.p.ram := by
  intro m c' t
  rcases h with ⟨w, ld, le⟩ | w
  · exact (walk_celled R hn (Due.dried_entry Due.dried_walk w.entry g.dry) w.phase (b := 3066)
      ⟨fun _ => by rw [Due.dryWalk_end, ← walk_end]; exact ld, fun _ => le, w.low, w.high⟩ (by decide) hl d p m c' t).2
  · exact (near_celled R hn (Due.dried_entry Due.dried_near w.entry g.dry) w.phase w.low w.high hl d g.keel p m c' t).2

/-- **The step.** -/
theorem Stage.celled {k : Nat} (hk : k < 231) (h : Stage Approach (1031 + k) c) (e8 : c.p.ram 0x0E = 8) (g : Timely c.p.ram) (d : Celled c.p.ram) (p : Poised c.p.ram) :
    ∀ m c', Tick oneOne c m c' → Celled c'.p.ram := by
  rcases h.phase_of.unjolted e8 with u | u
  · exact (h.ride u).celled approaching (by omega) (by omega) g d p
  · exact (h.ride u).celled (behind58 (N := 1262) (by decide)) (by omega) (by omega) g d p

/-! ## Carried along -/

/-- What is carried of the map, with the cells around the pole. -/
structure Mapping (r : Ram) : Prop where
  charts : Charts r
  celled : Celled r

theorem _root_.Smb.Level.Room.Risen.mapping {c : Plan.Core} (h : Risen c) : Mapping c.p.ram := ⟨h.charts, h.celled⟩

theorem Stage.mapping {k : Nat} (hk : k < 231) (h : Stage Approach (1031 + k) c) (e8 : c.p.ram 0x0E = 8) (g : Mapping c.p.ram) (p : Poised c.p.ram) :
    ∀ m c', Tick oneOne c m c' → Mapping c'.p.ram :=
  fun m c' t => ⟨h.bed hk e8 g.charts p m c' t, h.celled hk e8 g.charts.timely g.celled p m c' t⟩

/-- **`Bed.counted` with the cells around the pole**: carried together with a class `X` that gives `Poised`, and whose steps may use all of it. -/
theorem Bed.counted_cells {X : Nat → Cls} (start : ∀ {q : Nat} {c : Plan.Core}, 1015 ≤ q → Unit.Departs q c.p.ram → Risen c → c.p.ram 0x756 = 0 → X 0 q c) (poised : ∀ {k : Nat} {q c}, X k q c → c.p.ram 0x0E = 8 → Poised c.p.ram)
    (stay : ∀ {k : Nat} {q c c'}, k < 231 → X k q c → Mapping c.p.ram → Stage Approach (1031 + k) c → c.p.ram 0x0E = 8 → c.p.ram 0x756 = 0 →
      Tick oneOne c 1 c' → c'.p.ram 9 = c.p.ram 9 → X k (q + 1) c')
    (next : ∀ {k : Nat} {q c c'}, k < 231 → X k q c → Mapping c.p.ram → Stage Approach (1031 + k) c → c.p.ram 0x0E = 8 → c.p.ram 0x756 = 0 →
      Tick oneOne c 1 c' → c'.p.ram 9 = c.p.ram 9 + 1 →
      X (k + 1) (q + 1) c') : Unit.Counted fun (k : Nat) q c => X k q c ∧ Mapping c.p.ram where
  start a l b z := ⟨start a l b z, b.mapping⟩
  stay hk x s e z t n := ⟨stay hk x.1 x.2 s e z t n, s.mapping hk e x.2 (poised x.1 e) _ _ t⟩
  next hk x s e z t n := ⟨next hk x.1 x.2 s e z t n, s.mapping hk e x.2 (poised x.1 e) _ _ t⟩

theorem Bed.counted_cells_of {X : Nat → Cls} (C : Unit.Counted X) (poised : ∀ {k : Nat} {q c}, X k q c → c.p.ram 0x0E = 8 → Poised c.p.ram) :
    Unit.Counted fun (k : Nat) q c => X k q c ∧ Mapping c.p.ram :=
  Bed.counted_cells C.start poised (fun hk x _ s e z t n => C.stay hk x s e z t n) fun hk x _ s e z t n => C.next hk x s e z t n

/-! ## Where he can be -/

/-- **From pixel 3089 on the map around the pole is there**: he is at most 240 pixels right of the screen's left edge. -/
theorem Mapping.there (h : Mapping r) (s : shown (hc r) = true) (low : 0 < Scroll.screen r) (world : Scroll.screen r < 0xFF00) (x : 3089 ≤ place r) : Base r :=
  h.celled.base h.charts.timely.keel (by have := (shown_right s low world).2; omega)

#print axioms Stage.celled
#print axioms Bed.counted_cells
#print axioms Mapping.there
end Smb.Level.Surface
