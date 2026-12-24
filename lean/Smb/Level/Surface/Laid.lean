import Smb.Level.Surface.RoverFar
import Smb.Level.Surface.BedCellsRun
import Smb.Level.Surface.Checked
import Smb.Level.Play.Stand
import Smb.Level.Surface.OpenRun
import Smb.Level.Surface.LullSheets
import Smb.Level.Surface.LullWalkTail
import Smb.Level.Surface.LullSoonTail
import Smb.Level.Surface.LullLastTail

/-!
# The map from the exit pipe to the pole, for a Mario of any size

`Laid c`: the state of play (`Ride Hale`: `walk` up to the loader's place 3066, `near` behind it), the loader in time (`Timely`) and the block buffer (`Opened`).
`Mapping` follows (`Laid.map`), and so does `shown` (`Laid.seen`). Nothing in it says how large he is, or what he is doing.

* `Risen.laid`: it holds when he comes out of the exit pipe.
* `Laid.goes`: a frame from normal control keeps it, for any size, if he is `Poised`, `Inside` and left of pixel 3152.5. There a frame leaves him left of the lane at 3155.
* `Laid.lies`: so does a frame in which he grows, is hurt or takes a flower and does not move, wherever he is, and the frame in which that ends.
* `Laid.step`: both together. `SmartingKept` is what is left: he is hurt and his routine runs (`$747` from `$F0` to `$CA`).
* `Laid.bare`: left of pixel 2674.5 the block buffer's column 6 has no tile of the pole.
* `laid_near`: `far_near` without `NextF.holds`, and with the map and `shown` from `Laid`.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Smb.Level.Stride (pace)
open Smb.Bound.Opening33 (X readX)
open Smb.Bound.SpeedLink (HC hc)

variable {c c' : Plan.Core} {l : Nat}

/-! ## One frame -/

/-- Before the frame he is left of pixel 3152.5, behind it left of 3155. The numbers 1261 and 1262 are only large enough for `Runner.slow`. -/
def OneOn (n : Nat) (_ : X) (p : Nat) : Prop := n = 1261 ∧ p < 807040 ∨ n = 1262 ∧ p < 807680

theorem one_on : Runner 3155 1262 OneOn where
  move {n x p x' p'} hn h f := by
    obtain ⟨d, _, hp, hd⟩ := f.succ
    unfold OneOn at *; omega
  short hn h := by unfold OneOn at h; omega
  slow h := by unfold OneOn at h; omega

/-- What a frame from normal control leaves of him, short of the ends of a life. -/
def Whole (r : Ram) : Prop := Hale r ∧ pace r < 807680 ∧ (r 0x0E = 8 ∧ r 0x747 = 0 ∨ (r 0x0E = 9 ∨ r 0x0E = 0xA ∨ r 0x0E = 0xC) ∧ r 0x747 = 0xFF) ∧ r 0x70B = 0

theorem one_law (hl : l + 3 < 0xFF00) : Law (Unjolted OneOn 1261) (fun r => r 0x0E = 0xB ∧ r 0x756 = 0 ∨ Down r ∨ Whole r) l := by
  intro A s0 top K C lane b c he h T hb
  obtain ⟨safe, x⟩ := C.loose (N := 1262) (by rw [lane]; exact one_on) (by omega) he h T hb hl
  refine ⟨safe, fun m c' t => ?_⟩
  obtain ⟨m1, e⟩ := x m c' t
  refine ⟨m1, { e with ram := ⟨e.ram.1, ⟨?_, e.ram.2.1.2⟩, e.ram.2.2⟩ }⟩
  have short {r : Ram} (h : RunsBy OneOn (1261 + 1) r) : pace r < 807680 := by
    have := h _ (.inl rfl)
    unfold OneOn at this; omega
  rcases e.ram.2.1.1 with h | h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr ⟨h.hale, short h.run, .inl ⟨h.engine, h.timer⟩, h.size⟩)
  · exact .inr (.inr ⟨h.hale, short h.run, .inr ⟨h.engine, h.timer⟩, h.size⟩)

/-! ## The class -/

/-- **The map, the loader in time, and the state of play they are carried in.** -/
structure Laid (c : Plan.Core) : Prop where
  ride : Ride Hale 3155 c
  timely : Timely c.p.ram
  opened : Opened c.p.ram

/-- The bound of the screen may be as low as the screen allows. -/
theorem Ride.tighten {P : Ram → Prop} {l l' : Nat} {c : Plan.Core} (h : Ride P l c) (hl : Scroll.screen c.p.ram ≤ l') : Ride P l' c := by
  rcases h with ⟨g, a, b⟩ | g
  · exact .first { g with high := hl } a b
  · exact .second { g with high := hl }

theorem Laid.map (h : Laid c) : Mapping c.p.ram := h.opened.mapping h.timely
theorem Laid.hale (h : Laid c) : Hale c.p.ram := h.ride.holds
/-- He is on the screen. -/
theorem Laid.seen (h : Laid c) : Stride.shown (hc c.p.ram) = true := h.hale.firm.shown
theorem Laid.screen (h : Laid c) : Scroll.screen c.p.ram ≤ 3155 := by
  rcases h.ride with ⟨g, _, _⟩ | g
  · exact g.high
  · exact g.high
theorem Laid.world (h : Laid c) : (hc c.p.ram).L < 0xFF00 :=
  UInt16.lt_iff_toNat_lt.2 (by rw [← screen_left]; exact Nat.lt_of_le_of_lt h.screen (by decide))

theorem _root_.Smb.Level.Room.Risen.laid (h : Risen c) : Laid c :=
  ⟨((h.ride (k := 9624) (by omega)).1.mono (fun u => u.hale) (Nat.le_refl _)).tighten (by have := h.screen; omega), h.timely, h.opened⟩

/-- **A frame from normal control**, for a Mario of any size, left of pixel 3152.5: the map is kept however it ends, and `Laid` unless he is down or dying. -/
theorem Laid.goes (h : Laid c) (e8 : c.p.ram 0x0E = 8) (z7 : c.p.ram 0x747 = 0) (z : c.p.ram 0x70B = 0) (p : Poised c.p.ram) (i : Inside c.p.ram)
    (lane : placeR c.p.ram < 807040) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Mapping c'.p.ram ∧ Opened c'.p.ram ∧
      (Down c'.p.ram ∨ c'.p.ram 0x0E = 0xB ∧ c'.p.ram 0x756 = 0 ∨ Laid c' ∧ Whole c'.p.ram) := by
  have pl := Soon.pace_place i h.world
  have r : Ride (Unjolted OneOn 1261) 3155 c := h.ride.mono (fun g => ⟨g, e8, z7, z, fun _ _ => .inl ⟨rfl, by omega⟩⟩) (Nat.le_refl _)
  obtain ⟨safe, x⟩ := r.next walk_checks near_checks (one_law (by decide)) (n := 1262) (by decide)
  refine ⟨safe, fun m c' t => ?_⟩
  have T : Timely c'.p.ram := r.keel one_on (by decide) (by decide) h.timely m c' t
  have O : Opened c'.p.ram := (h.opened.frame (Entry.widen near_last_area h.ride.near.1) h.timely.keel ⟨p, h.hale, h.world, i, e8, z7, z⟩ (by omega) m c' t).2
  obtain ⟨m1, y⟩ := x m c' t
  refine ⟨m1, O.mapping T, O, ?_⟩
  rcases y with ⟨d, y⟩ | y | y
  · rcases y.holds with k | k | k
    · exact .inr (.inl k)
    · exact absurd k d
    · have := screen_pace c'.p.ram
      have := k.2.1
      exact .inr (.inr ⟨⟨(y.mono (fun _ => k.1) (Nat.le_refl _)).tighten (by omega), T, O⟩, k⟩)
  · exact .inl (.inl y.engine)
  · exact .inl (.inr y.engine)

/-! ## The frames in which he is frozen -/

namespace Rest
open Bed Stride
theorem walk_start : lullWalk.startOk allCells = true := by native_decide
theorem walk_gate : lullWalk.gateOk headHints allCells = true := by native_decide
theorem walk_low : (gAt lullWalk.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem walk_calm : walkLull.Checks :=
  ⟨walk_start, ⟨headHints, walk_gate⟩, fun d hd => ⟨headHints ++ Map.calmHints, List.all_eq_true.1 walk_heads d hd⟩, ⟨tailHints ++ Map.markHints, walk_tail⟩, Area.routine walk_loader, walk_low⟩

theorem soon_size : lullSoon.ext.size = 1 := by native_decide
theorem soon_start : lullSoon.startOk allCells = true := by native_decide
theorem soon_gate : lullSoon.gateOk nearHints allCells = true := by native_decide
theorem soon_low : (gAt lullSoon.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem soon_calm : soonLull.Checks :=
  ⟨soon_start, ⟨nearHints, soon_gate⟩, fun d hd => ⟨nearHints ++ Map.calmHints, List.all_eq_true.1 soon_heads d hd⟩, ⟨tailHints ++ Map.markHints ++ Open.foeHints, soon_tail⟩, Bed.Loads.spec soon_loads soon_size, soon_low⟩

theorem last_size : lullLast.ext.size = 1 := by native_decide
theorem last_start : lullLast.startOk allCells = true := by native_decide
theorem last_gate : lullLast.gateOk nearHints allCells = true := by native_decide
theorem last_low : (gAt lullLast.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem last_calm : lastLull.Checks :=
  ⟨last_start, ⟨nearHints, last_gate⟩, fun d hd => ⟨nearHints ++ Map.calmHints, List.all_eq_true.1 last_heads d hd⟩, ⟨tailHints ++ Map.markHints ++ Open.foeHints, last_tail⟩, Bed.Loads.spec last_loads last_size, last_low⟩

/-- What the loader's turn leaves of `Truck` and `Keel`. -/
theorem rest_kept {A : Area} {b s l : Nat} {r r' : Ram} (u : Lull.Lulled A r r') (T : Truck True A.listEnd b s l r) (hb : b < 16 * A.lastCol) (g : Keel 0 r) (f : r 0x72C ≠ 0xFF)
    (o : Opened r') : Keel 0 r' ∧ Truck True A.listEnd b s l r' := by
  obtain ⟨x, y, h1, h2, h3⟩ := u.load
  have Tx := T.congr h1
  have e : ∀ a ∈ loading.held, y a = r' a := fun a ha => (h3 a ha).symm
  have k : Keel 0 y := Keel.still (g.congr h1) h2 (Tx.load trivial).1 (by rw [h1 _ (by decide)]; exact f) fun z => by
    have := o.over (by rw [← e _ (by decide)]; exact z)
    unfold Smb.Sum.column at this ⊢
    rw [e 0x725 (by decide), e 0x726 (by decide)]; exact this
  exact ⟨k.congr h3, (Tx.loaded (fun _ => hb) h2).congr h3⟩
end Rest

/-- What a frozen frame leaves of him: he is dying, or still there. -/
def Kept (c c' : Plan.Core) : Prop :=
  c'.p.ram 0x0E = 0xB ∧ c'.p.ram 0x756 = 0 ∨ Laid c' ∧ Drift c.p.ram c'.p.ram ∧ c'.p.ram 0x0E ∈ ([8, 9, 0xA, 0xC] : List UInt8)

open Rest Bed in
/-- **A frame in which he grows, is hurt or takes a flower, and does not move**, wherever he is, the last one included: the map is kept however it ends, and `Laid` unless he is dying. -/
theorem Laid.lies (h : Laid c) (L : Lull.Lying c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Mapping c'.p.ram ∧ Opened c'.p.ram ∧ Kept c c' := by
  have g := h.timely.keel
  have gap := g.gap
  have few := keel_few g
  have fin := h.opened.fin
  rcases h.ride with ⟨w, ld, le⟩ | w
  · -- before the pole is loaded
    have B : bareSheet.Holds c.p.ram := by
      have far := ld.2
      rcases h.opened with ⟨e, i, hi, k⟩ | ⟨e, i, hi, k⟩
      · have q := (placed_end (List.all_eq_true.1 Open.soon_placed i hi) k).1
        have hi : 0 ≤ i ∧ i ≤ 84 := Sheet.mem_calls.1 hi
        have := (end_facts (i := i) (by omega)).2.2.2.1
        exact turned (List.all_eq_true.1 to_bare i (List.mem_range.2 (by omega))) (Due.dried_entry Due.dried_walk w.entry h.timely.dry).ram.mem.glob e k
      · have q := (placed_end (List.all_eq_true.1 Open.last_placed i hi) k).1
        have hi : 73 ≤ i ∧ i ≤ 156 := Sheet.mem_calls.1 hi
        have := (end_facts (i := i) (by omega)).2.2.2.2.2
        omega
    have T : Truck True lullWalk.listEnd 3066 0 3155 c.p.ram := ⟨fun _ => by rw [Rest.walk_end.1]; exact Smb.Level.Surface.walk_end ▸ ld, fun _ => le, w.low, w.high⟩
    have room : 3066 < 16 * lullWalk.lastCol := by rw [Rest.walk_end.2]; decide
    have x := walk_calm.frame (sheet_entry lull_walk (Due.dried_entry Due.dried_walk w.entry h.timely.dry) B) L T room
      fun x p => UInt8.le_iff_toNat_le.2 (p.page (n := 11) (by decide))
    refine ⟨Rest.walk_spec ▸ x.1, fun m c' t => ?_⟩
    obtain ⟨m1, e⟩ := x.2 m c' (by rw [Rest.walk_spec]; exact t)
    obtain ⟨M, e', i, hi, k⟩ := (sheet_mem lull_walk).1 e.ram.1.mem
    have hi : 0 ≤ i ∧ i ≤ 32 := Sheet.mem_calls.1 hi
    have O : Opened c'.p.ram := .inl (turned (List.all_eq_true.1 of_bare i (List.mem_range.2 (by omega))) (fun _ => rfl) e' k)
    obtain ⟨W, D⟩ := (Due.dried Due.dried_walk).1 M
    obtain ⟨K, T'⟩ := rest_kept e.ram.2 T room g fin O
    refine ⟨m1, O.mapping ⟨K, D⟩, O, e.ram.2.him.imp id fun ⟨d, does⟩ => ⟨⟨.first ⟨{ e with ram := ⟨W, e.ram.1.two, e.ram.1.decimal⟩ }, ?_, d.hale h.hale, T'.low, T'.high⟩
      ?_ (T'.lead trivial), ⟨K, D⟩, O⟩, d, does⟩⟩
    · exact Entry.aligned x.1 (by rw [Rest.walk_spec]; exact t) e (flags_a5 walk_flags W)
    · have := T'.load trivial
      rw [Rest.walk_end.1] at this; exact Smb.Level.Surface.walk_end ▸ this
  · have E := Due.dried_entry Due.dried_near w.entry h.timely.dry
    rcases h.opened.sort few with ⟨s, far⟩ | ⟨s, far⟩
    · have T : Truck True lullSoon.listEnd 3263 2683 3155 c.p.ram := ⟨fun _ => ⟨by rw [Rest.soon_end.1]; exact fin, far⟩, fun _ => Nat.le_of_eq gap, w.low, w.high⟩
      have room : 3263 < 16 * lullSoon.lastCol := by rw [Rest.soon_end.2]; decide
      have x := soon_calm.frame (sheet_entry lull_soon E s) L T room fun x p => Map.short_of ⟨p.1, Nat.le_trans p.2 (by decide)⟩
      refine ⟨Rest.soon_spec ▸ x.1, fun m c' t => ?_⟩
      obtain ⟨m1, e⟩ := x.2 m c' (by rw [Rest.soon_spec]; exact t)
      obtain ⟨M, S⟩ := (sheet_mem lull_soon).1 e.ram.1.mem
      have O : Opened c'.p.ram := .inl S
      obtain ⟨W, D⟩ := (Due.dried Due.dried_near).1 M
      obtain ⟨K, T'⟩ := rest_kept e.ram.2 T room g fin O
      exact ⟨m1, O.mapping ⟨K, D⟩, O, e.ram.2.him.imp id fun ⟨d, does⟩ => ⟨⟨.second ⟨{ e with ram := ⟨W, e.ram.1.two, e.ram.1.decimal⟩ },
        Entry.aligned x.1 (by rw [Rest.soon_spec]; exact t) e (flags_a5 near_flags W), d.hale h.hale, T'.low, T'.high⟩, ⟨K, D⟩, O⟩, d, does⟩⟩
    · have T : Truck True lullLast.listEnd 3539 2683 3155 c.p.ram :=
        ⟨fun _ => ⟨by rw [Rest.last_end.1]; exact fin, by have := w.high; omega⟩, fun _ => Nat.le_of_eq gap, w.low, w.high⟩
      have room : 3539 < 16 * lullLast.lastCol := by rw [Rest.last_end.2]; decide
      have x := last_calm.frame (sheet_entry lull_last E s) L T room fun x p => Bed.tail_of ⟨p.1, Nat.le_trans p.2 (by decide)⟩
      refine ⟨Rest.last_spec ▸ x.1, fun m c' t => ?_⟩
      obtain ⟨m1, e⟩ := x.2 m c' (by rw [Rest.last_spec]; exact t)
      obtain ⟨M, S⟩ := (sheet_mem lull_last).1 e.ram.1.mem
      have O : Opened c'.p.ram := .inr S
      obtain ⟨W, D⟩ := (Due.dried Due.dried_near).1 M
      obtain ⟨K, T'⟩ := rest_kept e.ram.2 T room g fin O
      exact ⟨m1, O.mapping ⟨K, D⟩, O, e.ram.2.him.imp id fun ⟨d, does⟩ => ⟨⟨.second ⟨{ e with ram := ⟨W, e.ram.1.two, e.ram.1.decimal⟩ },
        Entry.aligned x.1 (by rw [Rest.last_spec]; exact t) e (flags_a5 near_flags W), d.hale h.hale, T'.low, T'.high⟩, ⟨K, D⟩, O⟩, d, does⟩⟩

/-! ## Any frame -/

/-- He is hurt, and his own routine runs: `$747` goes down from `$F0` to `$CA`. -/
def Smarting (r : Ram) : Prop := r 0x0E = 0xA ∧ Play.within 0xCA 0xF0 (r 0x747) = true
/-- What is asked of him when his routine runs. -/
structure Settled (r : Ram) : Prop where
  poised : Poised r
  inside : Inside r
  lane : placeR r < 807040
theorem Steer.Fit7.settled {r : Ram} (f : Steer.Fit7 r) (h : placeR r < 807040) : Settled r := ⟨⟨f.airy, f.page, f.grounded, fun _ => f.inside⟩, f.inside, h⟩
/-- **What every frame leaves**: the map, however it ends, and `Laid` unless he is down or dying. -/
def Lasts (c' : Plan.Core) : Prop :=
  Mapping c'.p.ram ∧ Opened c'.p.ram ∧ (Down c'.p.ram ∨ c'.p.ram 0x0E = 0xB ∧ c'.p.ram 0x756 = 0 ∨ Laid c')
/-- **Not proved here**: the frames in which he is hurt and moves. -/
def SmartingKept : Prop := ∀ c, Laid c → Smarting c.p.ram → Settled c.p.ram → Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Lasts c'

/-- **One frame, whatever he is doing**, from the exit pipe to pixel 3152.5: he is under control, or frozen, or hurt and moving (`SmartingKept`). -/
theorem Laid.step (A : SmartingKept) (h : Laid c)
    (s : Settled c.p.ram ∧ (c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0 ∨ Smarting c.p.ram) ∨ Lull.Lying c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Lasts c' := by
  rcases s with ⟨s, ⟨e8, z7, z⟩ | a⟩ | l
  · have x := h.goes e8 z7 z s.poised s.inside s.lane
    exact ⟨x.1, fun m c' t => have ⟨one, M, O, k⟩ := x.2 m c' t; ⟨one, M, O, k.imp id fun k => k.imp id (·.1)⟩⟩
  · exact A c h a s
  · have x := h.lies l
    exact ⟨x.1, fun m c' t => have ⟨one, M, O, k⟩ := x.2 m c' t; ⟨one, M, O, .inr (k.imp id (·.1))⟩⟩

/-- `Lying` in the words of `Idle.Frozen` (Play/Stand.lean), with the frame in which it ends. -/
theorem lying_of {r : Ram} (h : Idle.Frozen r ∨ (r 0x0E = 9 ∧ r 0x747 = 0xC5 ∨ r 0x0E = 0xC ∧ r 0x747 = 0xC1 ∨ r 0x0E = 0xA ∧ r 0x747 = 0xC9)) : Lull.Lying r := by
  have w {a u : UInt8} (h : a ≤ u) : Play.within a 0xFF u = true := within_iff.2 ⟨UInt8.le_iff_toNat_le.1 h, by have := u.toNat_lt; show _ ≤ 255; omega⟩
  rcases h with (⟨e, u⟩ | ⟨e, u⟩ | ⟨e, u⟩) | ⟨e, u⟩ | ⟨e, u⟩ | ⟨e, u⟩
  · exact ⟨(9, 0xC6, 0xFF), by decide, e, w u⟩
  · exact ⟨(0xC, 0xC2, 0xFF), by decide, e, w u⟩
  · exact ⟨(0xA, 0xF1, 0xFF), by decide, e, w u⟩
  · exact ⟨(9, 0xC5, 0xC5), by decide, e, by rw [u]; decide⟩
  · exact ⟨(0xC, 0xC1, 0xC1), by decide, e, by rw [u]; decide⟩
  · exact ⟨(0xA, 0xC9, 0xC9), by decide, e, by rw [u]; decide⟩

/-! ## Column 6 -/

/-- Column 6 of the block buffer's first half: column 198, the pole's, once it is drawn; column 166 before that. -/
def poleColumn : List UInt16 := (List.range 11).map fun i => (0x506 + 16 * i).toUInt16

theorem walk_bare : (poleColumn.all fun a => !(gAt walk.G a).mem 0x24 && !(gAt walk.G a).mem 0x25) = true := by native_decide

/-- **Left of pixel 2674.5 column 6 has no tile of the pole**: the loader is at column 191 or before it. -/
theorem Laid.bare (h : Laid c) (hi : placeR c.p.ram < 684672) : ∀ a ∈ poleColumn, c.p.ram a ≠ 0x24 ∧ c.p.ram a ≠ 0x25 := by
  intro a ha
  rcases h.ride with ⟨g, _, _⟩ | g
  · have k := List.all_eq_true.1 walk_bare a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
    have m := g.entry.ram.mem.glob a
    exact ⟨fun e => (by rw [e, k.1] at m; cases m), fun e => (by rw [e, k.2] at m; cases m)⟩
  · have low := g.low
    have high := g.high
    have s := (shown_right h.seen (by omega) (by omega)).1
    rw [place_split] at s
    unfold placeR at hi
    omega

/-! ## `far_near` with it -/

/-- **One tick for anyone left of pixel 3009.5**, with the map from `Laid`: he never takes hold of anything. `drawn` as in `far_near`. -/
theorem laid_near {n : Nat} (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : Steer.Fit8 c.p.ram) (H : Herd n n c.p.ram) (v : Steer.Rove c.p.ram)
    (L : Laid c) (hi : placeR c.p.ram < 770432) (drawn : 749952 ≤ placeR c.p.ram → 2704 ≤ Scroll.screen c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ Steer.NextF n c c' ∧ Mapping c'.p.ram ∧ Opened c'.p.ram ∧
      c'.p.ram 0x0E ≠ 4 ∧ c'.p.ram 0x0E ≠ 5 ∧ (Down c'.p.ram ∨ c'.p.ram 0x0E = 0xB ∧ c'.p.ram 0x756 = 0 ∨ Laid c' ∧ Whole c'.p.ram) := by
  obtain ⟨e8, z7, z⟩ := S.play
  have x := Steer.far_near hn E S f H v L.map L.seen hi drawn
  have st := f.toFit7.settled (by omega)
  have y := L.goes e8 z7 z st.poised st.inside st.lane
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨one, a, b⟩ := x.2 m c' t
  obtain ⟨_, M, O, k⟩ := y.2 m c' t
  have free : c'.p.ram 0x0E ≠ 4 ∧ c'.p.ram 0x0E ≠ 5 := by
    rcases k with (e | e) | e | ⟨_, _, _, e | ⟨e | e | e, _⟩, _⟩
    · rw [e]; decide
    · rw [e]; decide
    · rw [e.1]; decide
    · rw [e.1]; decide
    · rw [e]; decide
    · rw [e]; decide
    · rw [e]; decide
  exact ⟨one, a, b, M, O, free.1, free.2, k⟩

#print axioms Risen.laid
#print axioms Laid.goes
#print axioms Laid.lies
#print axioms Laid.step
#print axioms Laid.bare
#print axioms laid_near
end Smb.Level.Surface
