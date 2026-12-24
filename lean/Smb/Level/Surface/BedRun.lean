import Smb.Level.Surface.BedPoise
import Smb.Level.Surface.BedFloor
import Smb.Level.Surface.BedWalkHead
import Smb.Level.Surface.BedWalkTail
import Smb.Level.Surface.BedWalkGate
import Smb.Level.Surface.BedNearHead
import Smb.Level.Surface.BedNearTail
import Smb.Level.Surface.BedNearGate
import Smb.Level.Surface.DueRun
import Smb.Level.Surface.ApproachStill

/-!
# The floor is carried from the exit pipe to the pole

`Charts r` is what is carried: the loader is in time, there is no coin (`Timely`), and the floor is in the block buffer (`Bedded`).

* `Risen.charts`: it holds when he comes out of the exit pipe.
* `Ride.bed`, `Stage.bed`: a frame from normal control keeps it, in both stages, paused or not, however it ends, if he is `Poised` before it.
* `Bed.counted`: carried together with a class `X` that gives `Poised`, and whose own steps may use the floor.
* `Charts.floor`: every column from the exit pipe to the screen's right edge and 96 pixels further has floor in row 11.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.Opening33 (X)
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Unit (Carried)

namespace Bed
theorem walk_alt : bedWalk.Alt bedWalkKit heights := ⟨bedWalk_start, bedWalk_gate, Area.routine bedWalk_loader, bedWalk_low, bedWalk_tail, bedWalk_head⟩
theorem near_alt : bedNear.Alt bedNearKit heights := ⟨bedNear_start, bedNear_gate, Area.routine bedNear_loader, bedNear_low, bedNear_tail, bedNear_head⟩
end Bed

/-- **What is carried of the map**: the loader is in time, no coin is in the block buffer, and the floor is. -/
structure Charts (r : Ram) : Prop where
  timely : Timely r
  bedded : Bedded r

theorem _root_.Smb.Level.Room.Risen.charts {c : Plan.Core} (h : Risen c) : Charts c.p.ram := ⟨h.timely, h.bedded⟩

variable {F : Nat → X → Nat → Prop} {N n b l : Nat} {c : Plan.Core} {r : Ram}

theorem walk_bed (R : Runner 3155 N F) (hn : n < N) (he : Entry Due.dryWalk.Between c) (h : Unjolted F n c.p.ram)
    (T : Truck True Due.dryWalk.listEnd b 0 l c.p.ram) (hb : b + 3 ≤ 3069) (hl : l + 3 < 0xFF00) (d : Bedded c.p.ram) (p : Poised c.p.ram) :
    ∀ m c', Tick oneOne c m c' → m = 1 ∧ Bedded c'.p.ram := by
  have land := Bed.bedWalkKit.dry _ (Bed.bed_entry Bed.bed_walk he d).ram.mem
  have x := Bed.walk_alt.frame R hn (Bed.bed_entry Bed.bed_walk he d) h (by rw [Bed.bedWalk_end, ← Due.dryWalk_end]; exact T) (fun _ => hb) hl
    (p.ahead h.hale h.engine h.size land (T.world (by omega)))
  rw [Bed.bedWalk_spec] at x
  exact fun m c' t => ⟨(x.2 m c' t).1, ((Bed.bed_mem Bed.bed_walk).1 (x.2 m c' t).2).2⟩

theorem near_bed (R : Runner 3155 N F) (hn : n < N) (he : Entry Due.dryNear.Between c) (h : Unjolted F n c.p.ram)
    (low : 2683 ≤ Scroll.screen c.p.ram) (high : Scroll.screen c.p.ram ≤ l) (hl : l + 3 < 0xFF00) (d : Bedded c.p.ram) (p : Poised c.p.ram) :
    ∀ m c', Tick oneOne c m c' → m = 1 ∧ Bedded c'.p.ram := by
  have land := Bed.bedNearKit.dry _ (Bed.bed_entry Bed.bed_near he d).ram.mem
  have T : Truck False Bed.bedNear.listEnd 0 2683 l c.p.ram := ⟨fun i => i.elim, fun i => i.elim, low, high⟩
  have x := Bed.near_alt.frame R hn (Bed.bed_entry Bed.bed_near he d) h T (fun i => i.elim) hl (p.ahead h.hale h.engine h.size land (T.world (by omega)))
  rw [Bed.bedNear_spec] at x
  exact fun m c' t => ⟨(x.2 m c' t).1, ((Bed.bed_mem Bed.bed_near).1 (x.2 m c' t).2).2⟩

/-- **From normal control a frame keeps the floor and the loader in time**, in both stages, if he is `Poised` before it. -/
theorem Ride.bed (R : Runner 3155 N F) (hn : n < N) (hl : l + 3 < 0xFF00) (h : Ride (Unjolted F n) l c) (g : Charts c.p.ram) (p : Poised c.p.ram) :
    ∀ m c', Tick oneOne c m c' → Charts c'.p.ram := by
  refine fun m c' t => ⟨h.keel R hn hl g.timely m c' t, ?_⟩
  rcases h with ⟨w, ld, le⟩ | w
  · exact (walk_bed R hn (Due.dried_entry Due.dried_walk w.entry g.timely.dry) w.phase (b := 3066)
      ⟨fun _ => by rw [Due.dryWalk_end, ← walk_end]; exact ld, fun _ => le, w.low, w.high⟩ (by decide) hl g.bedded p m c' t).2
  · exact (near_bed R hn (Due.dried_entry Due.dried_near w.entry g.timely.dry) w.phase w.low w.high hl g.bedded p m c' t).2

theorem Stage.ride {P : Ram → Prop} (h : Stage F n c) (e : P c.p.ram) : Ride P (40 + 3 * n) c := by
  rcases h with ⟨g, a, b⟩ | g
  · exact .first ⟨g.entry, g.aligned, e, g.low, g.high⟩ a b
  · exact .second ⟨g.entry, g.aligned, e, g.low, g.high⟩

theorem Stage.phase_of (h : Stage F n c) : Before F n c.p.ram := by
  rcases h with ⟨g, _, _⟩ | g
  · exact g.phase
  · exact g.phase

/-- **The step.** -/
theorem Stage.bed {k : Nat} (hk : k < 231) (h : Stage Approach (1031 + k) c) (e8 : c.p.ram 0x0E = 8) (g : Charts c.p.ram) (p : Poised c.p.ram) :
    ∀ m c', Tick oneOne c m c' → Charts c'.p.ram := by
  rcases h.phase_of.unjolted e8 with u | u
  · exact (h.ride u).bed approaching (by omega) (by omega) g p
  · exact (h.ride u).bed (behind58 (N := 1262) (by decide)) (by omega) (by omega) g p

/-! ## Carried along -/

/-- **With a class `X` that says of him what is needed** (`poised`), and whose steps may use the floor and the loader's place, both are carried from the exit pipe to the pole. -/
theorem Bed.counted {X : Nat → Cls} (start : ∀ {q : Nat} {c : Plan.Core}, 1015 ≤ q → Unit.Departs q c.p.ram → Risen c → c.p.ram 0x756 = 0 → X 0 q c) (poised : ∀ {k : Nat} {q c}, X k q c → c.p.ram 0x0E = 8 → Poised c.p.ram)
    (stay : ∀ {k : Nat} {q c c'}, k < 231 → X k q c → Charts c.p.ram → Stage Approach (1031 + k) c → c.p.ram 0x0E = 8 → c.p.ram 0x756 = 0 →
      Tick oneOne c 1 c' → c'.p.ram 9 = c.p.ram 9 → X k (q + 1) c')
    (next : ∀ {k : Nat} {q c c'}, k < 231 → X k q c → Charts c.p.ram → Stage Approach (1031 + k) c → c.p.ram 0x0E = 8 → c.p.ram 0x756 = 0 →
      Tick oneOne c 1 c' → c'.p.ram 9 = c.p.ram 9 + 1 →
      X (k + 1) (q + 1) c') : Unit.Counted fun (k : Nat) q c => X k q c ∧ Charts c.p.ram where
  start a l b z := ⟨start a l b z, b.charts⟩
  stay hk x s e z t n := ⟨stay hk x.1 x.2 s e z t n, s.bed hk e x.2 (poised x.1 e) _ _ t⟩
  next hk x s e z t n := ⟨next hk x.1 x.2 s e z t n, s.bed hk e x.2 (poised x.1 e) _ _ t⟩

theorem Bed.counted_of {X : Nat → Cls} (C : Unit.Counted X) (poised : ∀ {k : Nat} {q c}, X k q c → c.p.ram 0x0E = 8 → Poised c.p.ram) :
    Unit.Counted fun (k : Nat) q c => X k q c ∧ Charts c.p.ram :=
  Bed.counted C.start poised (fun hk x _ s e z t n => C.stay hk x s e z t n) fun hk x _ s e z t n => C.next hk x s e z t n

/-! ## What it says of the floor -/

/-- Row 11 of the block buffer for column `k` of the level. -/
def floorCell (k : Nat) : UInt16 := (if k / 16 % 2 = 0 then 0x5B0 + k % 16 else 0x680 + k % 16).toUInt16

/-- **There is floor under every place he can come to**: row 11 of column `k` is `$54` for the columns from 160 to 215 that start less than 353 pixels right of the
screen's left edge. The screen's right edge is at 255. -/
theorem Charts.floor (h : Charts r) {k : Nat} (lo : 160 ≤ k) (hi : k < 216) (s : 16 * k < Scroll.screen r + 353) : r (floorCell k) = 0x54 := by
  have e (a : Nat) (ha : a ∈ Bed.early) := h.bedded.early ha
  have go : ∀ k < 216, 160 ≤ k → (184 ≤ k ∧ k < 192 ∧ floorCell k = (0x688 + (k - 184)).toUInt16) ∨ ∃ a ∈ Bed.early, floorCell k = a.toUInt16 := by native_decide
  rcases go k hi lo with ⟨a, b, c⟩ | ⟨a, ha, c⟩
  · rw [c]; exact h.bedded.drawn h.timely.keel (by omega) (by omega)
  · rw [c]; exact e a ha

/-- Once the screen is at pixel 2704 (and the loader behind column 191) all 32 cells are floor. -/
theorem Charts.all (h : Charts r) (s : 2704 ≤ Scroll.screen r) (k : Nat) : r (floorCell k) = 0x54 := by
  have := h.bedded.all h.timely.keel s (m := k % 32) (by omega)
  have e : floorCell k = (if k % 32 < 16 then 0x5B0 + k % 32 else 0x670 + k % 32).toUInt16 := by
    unfold floorCell
    by_cases c : k % 32 < 16
    · rw [ite_eq_left (by omega), ite_eq_left c]; congr 2; omega
    · rw [ite_eq_right (by omega), ite_eq_right c]; congr 1; omega
  rw [e]; exact this

#print axioms Ride.bed
#print axioms Bed.counted
#print axioms Charts.floor
#print axioms Charts.all
end Smb.Level.Surface
