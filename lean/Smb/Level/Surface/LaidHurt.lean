import Smb.Level.Surface.Laid
import Smb.Level.Surface.HurtHeights
import Smb.Level.Surface.SmartMoves
import Smb.Level.Surface.SmartSizes
import Smb.Level.Surface.SmartTailWalk
import Smb.Level.Surface.SmartTailSoon
import Smb.Level.Surface.SmartTailLast

/-!
# The map behind the frames in which he is hurt and moves

* `Laid.hurts`: a frame with `$0E` = `$A` and `$747` from `$F0` to `$CA`, whether his size changes (`$70B` = 1) or not, keeps the map however it ends, and `Laid` unless he is dying. Asked for are his
  height (`Upright`, no `Inside`) and his place, left of pixel 3152. `HurtWent` says what has happened to him: his routine, once, and the collision with the blocks.
* `Laid.any`: one frame, whatever he is doing, with no premise left (`Laid.step` asked for `SmartingKept`).
* `pace_short`: his place left of pixel 3152, wherever he is on the screen, gives what is asked of `pace`.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Smb.Level.Stride (pace q32)
open Smb.Bound.SpeedLink (HC hc)

variable {c c' : Plan.Core}

namespace Rest
open Bed Stride
theorem walk_smart : lullWalk.Smarts Rest.walkKit Bed.heights stands :=
  ⟨by native_decide, ⟨headHints, by native_decide⟩, ⟨headHints ++ bedHints ++ Map.calmHints ++ Open.columnHints, walk_moves⟩, ⟨headHints ++ bedHints ++ Map.calmHints ++ Open.columnHints, walk_sizes⟩,
    ⟨tailHints ++ Map.markHints, walk_smart_tail⟩, Area.routine walk_loader, walk_low⟩
theorem soon_smart : lullSoon.Smarts soonKit Bed.heights stands :=
  ⟨by native_decide, ⟨nearHints, by native_decide⟩, ⟨nearHints ++ bedHints ++ Map.calmHints ++ Open.columnHints, soon_moves⟩, ⟨nearHints ++ bedHints ++ Map.calmHints ++ Open.columnHints, soon_sizes⟩,
    ⟨tailHints ++ Map.markHints ++ Open.foeHints, soon_smart_tail⟩, Bed.Loads.spec soon_loads soon_size, soon_low⟩
theorem bare_placed : (bareSheet.calls.all (placed bareSheet)) = true := by native_decide
theorem last_smart : lullLast.Smarts lastKit Bed.heights stands :=
  ⟨by native_decide, ⟨nearHints, by native_decide⟩, ⟨nearHints ++ bedHints ++ Map.calmHints ++ Open.columnHints, last_moves⟩, ⟨nearHints ++ bedHints ++ Map.calmHints ++ Open.columnHints, last_sizes⟩,
    ⟨tailHints ++ Map.markHints ++ Open.foeHints, last_smart_tail⟩, Bed.Loads.spec last_loads last_size, last_low⟩
end Rest

/-! ## What has happened to him -/

/-- **A frame in which he is hurt**: his routine as it is in normal control if `$70B` = 0 (`Play.Stepped`; `Stepped.freed`), or without the movement if `$70B` = 1 (`Sizing`), and the collision. -/
def HurtWent (r r' : Ram) : Prop := r 0x70B = 0 ∧ SmartWent Play.Stepped r r' ∨ r 0x70B = 1 ∧ SmartWent Sizing r r'

/-- He is dying, or he is hurt still, and is on the screen. -/
def HurtStill (r r' : Ram) : Prop := r' 0x0E = 0xB ∧ r' 0x756 = 0 ∨ Hale r' ∧ pace r' ≤ pace r + 768 ∧ r' 0x0E = 0xA

/-- **The frame in one area.** -/
theorem Rest.hurts {A : Area} {s0 top b l : Nat} {k : A.Kit s0 top} (K : A.Smarts k Bed.heights Rest.stands) (lane : k.lane = 3155) (sp : A.spec = oneOne) (fl : (gAt A.G 0x74E).sub (.set [1]) = true)
    (he : Entry A.Between c) (h : Hurts c.p.ram) (hB : c.p.ram 0x70B = 0 ∨ c.p.ram 0x70B = 1) (g : Hale c.p.ram) (u : Upright c.p.ram) (short : pace c.p.ram < 806912)
    (T : Truck k.watch A.listEnd b s0 l c.p.ram) (hb : k.watch → b + 3 ≤ top) (hl : l + 3 < 0xFF00) (q : Keel 0 c.p.ram) (n : c.p.ram 0x72C ≠ A.listEnd ∧ c.p.ram 0x72C ≠ 0xFF)
    (o : ∀ x, A.Mem x → x 0x72C = 0x62 → 202 ≤ Smb.Sum.column x) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧
      Entry (fun r => A.Between r ∧ HurtWent c.p.ram r ∧ HurtStill c.p.ram r ∧ Truck k.watch A.listEnd (b + 3) s0 (l + 3) r ∧ Keel 0 r) c' := by
  rw [← sp]
  have land : c.p.ram 0x74E ≠ 0 := by
    have : c.p.ram 0x74E = 1 := by simpa [VS.mem] using VS.sub_sound fl (he.ram.mem.glob 0x74E)
    rw [this]; decide
  rcases hB with z | z
  · have x := K.frame_of K.moves (fun _ => trivial) he h z g (fine_step (b := b) g z (by rw [h.1]; decide) T q hl) (by rw [lane]; omega) T hb hl
      (u.ahead g (by rw [h.1]; decide) z land) q n o
    exact ⟨x.1, fun m c' t => have ⟨one, e⟩ := x.2 m c' t; ⟨one, { e with ram := ⟨e.ram.1, .inl ⟨z, e.ram.2.went⟩, e.ram.2.alive, e.ram.2.truck, e.ram.2.keel⟩ }⟩⟩
  · have x := K.frame_of K.sizes (fun _ => trivial) he h z g (fine_stay (b := b) g T q hl) (by rw [lane]; omega) T hb hl (u.stays g) q n o
    exact ⟨x.1, fun m c' t => have ⟨one, e⟩ := x.2 m c' t; ⟨one, { e with ram := ⟨e.ram.1, .inr ⟨z, e.ram.2.went⟩, e.ram.2.alive, e.ram.2.truck, e.ram.2.keel⟩ }⟩⟩

theorem Rest.lands : (gAt lullWalk.G 0x74E).sub (.set [1]) = true ∧ (gAt lullSoon.G 0x74E).sub (.set [1]) = true ∧ (gAt lullLast.G 0x74E).sub (.set [1]) = true := by native_decide

open Rest Bed in
/-- **A frame in which he is hurt and his routine runs**: the map is kept however it ends, and `Laid` unless he is dying. -/
theorem Laid.hurts (h : Laid c) (H : Hurts c.p.ram) (hB : c.p.ram 0x70B = 0 ∨ c.p.ram 0x70B = 1) (u : Upright c.p.ram) (short : pace c.p.ram < 806912) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Mapping c'.p.ram ∧ Opened c'.p.ram ∧ HurtWent c.p.ram c'.p.ram ∧
      (c'.p.ram 0x0E = 0xB ∧ c'.p.ram 0x756 = 0 ∨ Laid c' ∧ c'.p.ram 0x0E = 0xA ∧ pace c'.p.ram ≤ pace c.p.ram + 768) := by
  have g := h.timely.keel
  have gap := g.gap
  have few := keel_few g
  have fin := h.opened.fin
  -- behind the frame the screen's edge is left of the lane
  have left {r : Ram} (p : pace r ≤ pace c.p.ram + 768) : Scroll.screen r ≤ 3155 := by have := screen_pace r; omega
  rcases h.ride with ⟨w, ld, le⟩ | w
  · have E := Due.dried_entry Due.dried_walk w.entry h.timely.dry
    have B : bareSheet.Holds c.p.ram := by
      have far := ld.2
      rcases h.opened with ⟨e, i, hi, k⟩ | ⟨e, i, hi, k⟩
      · have q := (placed_end (List.all_eq_true.1 Open.soon_placed i hi) k).1
        have hi : 0 ≤ i ∧ i ≤ 84 := Sheet.mem_calls.1 hi
        have := (end_facts (i := i) (by omega)).2.2.2.1
        exact turned (List.all_eq_true.1 to_bare i (List.mem_range.2 (by omega))) E.ram.mem.glob e k
      · have q := (placed_end (List.all_eq_true.1 Open.last_placed i hi) k).1
        have hi : 73 ≤ i ∧ i ≤ 156 := Sheet.mem_calls.1 hi
        have := (end_facts (i := i) (by omega)).2.2.2.2.2
        omega
    have ld' : Play.Behind lullWalk.listEnd 3066 c.p.ram := by rw [Rest.walk_end.1]; exact Smb.Level.Surface.walk_end ▸ ld
    have x := Rest.hurts (k := Rest.walkKit) (b := 3066) (l := 3155) walk_smart rfl Rest.walk_spec lands.1 (sheet_entry lull_walk E B) H hB h.hale u short
      ⟨fun _ => ld', fun _ => le, w.low, w.high⟩ (fun _ => by decide) (by decide) g ⟨ld'.1, fin⟩ fun x m => (sheet_mem lull_walk).1 m |>.2 |> over_of bare_placed (by decide)
    refine ⟨x.1, fun m c' t => ?_⟩
    obtain ⟨m1, e⟩ := x.2 m c' t
    obtain ⟨M, e', i, hi, k⟩ := (sheet_mem lull_walk).1 e.ram.1.mem
    have hi : 0 ≤ i ∧ i ≤ 32 := Sheet.mem_calls.1 hi
    have O : Opened c'.p.ram := .inl (turned (List.all_eq_true.1 of_bare i (List.mem_range.2 (by omega))) (fun _ => rfl) e' k)
    obtain ⟨W, D⟩ := (Due.dried Due.dried_walk).1 M
    obtain ⟨went, al, T, K⟩ := e.ram.2
    refine ⟨m1, O.mapping ⟨K, D⟩, O, went, al.imp id fun ⟨hale, p, does⟩ => ⟨⟨?_, ⟨K, D⟩, O⟩, does, p⟩⟩
    have a : Riding walk Hale 0 3155 c' := ⟨{ e with ram := ⟨W, e.ram.1.two, e.ram.1.decimal⟩ }, Entry.aligned x.1 t e (flags_a5 walk_flags W), hale, T.low, left p⟩
    have ld2 : Play.Behind lullWalk.listEnd 3069 c'.p.ram := T.load trivial
    rw [Rest.walk_end.1] at ld2
    have le2 : Lead 384 c'.p.ram := T.lead trivial
    by_cases h8 : ahead c'.p.ram ≤ 3066
    · exact .first a (Smb.Level.Surface.walk_end ▸ ⟨ld2.1, h8⟩) le2
    · exact .second ⟨a.entry.widen walk_near, a.aligned, hale, by unfold Lead at le2; omega, a.high⟩
  · have E := Due.dried_entry Due.dried_near w.entry h.timely.dry
    have done {A : Area} {S : Sheet} {s0 : Nat} {m : Nat} {c' : Plan.Core} {T : Ram → Prop} (ok : sheetOk Due.dryNear A S = true) (x : Safe oneOne c) (t : Tick oneOne c m c')
        (e : Entry (fun r => A.Between r ∧ T r) c') (O : Opened c'.p.ram) (K : Keel 0 c'.p.ram) (low : 2683 ≤ Scroll.screen c'.p.ram) (al : HurtStill c.p.ram c'.p.ram) :
        Mapping c'.p.ram ∧ (c'.p.ram 0x0E = 0xB ∧ c'.p.ram 0x756 = 0 ∨ Laid c' ∧ c'.p.ram 0x0E = 0xA ∧ pace c'.p.ram ≤ pace c.p.ram + 768) := by
      obtain ⟨W, D⟩ := (Due.dried Due.dried_near).1 ((sheet_mem ok).1 e.ram.1.mem).1
      exact ⟨O.mapping ⟨K, D⟩, al.imp id fun ⟨hale, p, does⟩ => ⟨⟨.second ⟨{ e with ram := ⟨W, e.ram.1.two, e.ram.1.decimal⟩ },
        Entry.aligned x t e (flags_a5 near_flags W), hale, low, left p⟩, ⟨K, D⟩, O⟩, does, p⟩⟩
    rcases h.opened.sort few with ⟨s, far⟩ | ⟨s, far⟩
    · have x := Rest.hurts (k := soonKit) (b := 3263) (l := 3155) soon_smart rfl Rest.soon_spec lands.2.1 (sheet_entry lull_soon E s) H hB h.hale u short
        ⟨fun _ => ⟨by rw [Rest.soon_end.1]; exact fin, far⟩, fun _ => Nat.le_of_eq gap, w.low, w.high⟩ (fun _ => by decide) (by decide) g ⟨by rw [Rest.soon_end.1]; exact fin, fin⟩
        fun x m => Opened.over (.inl ((sheet_mem lull_soon).1 m).2)
      refine ⟨x.1, fun m c' t => ?_⟩
      obtain ⟨m1, e⟩ := x.2 m c' t
      have O : Opened c'.p.ram := .inl ((sheet_mem lull_soon).1 e.ram.1.mem).2
      obtain ⟨went, al, T, K⟩ := e.ram.2
      have d := done (s0 := 0) lull_soon x.1 t e O K T.low al
      exact ⟨m1, d.1, O, went, d.2⟩
    · have x := Rest.hurts (k := lastKit) (b := 3539) (l := 3155) last_smart rfl Rest.last_spec lands.2.2 (sheet_entry lull_last E s) H hB h.hale u short
        ⟨fun _ => ⟨by rw [Rest.last_end.1]; exact fin, by have := w.high; omega⟩, fun _ => Nat.le_of_eq gap, by omega, w.high⟩ (fun _ => by decide) (by decide) g
        ⟨by rw [Rest.last_end.1]; exact fin, fin⟩ fun x m => Opened.over (.inr ((sheet_mem lull_last).1 m).2)
      refine ⟨x.1, fun m c' t => ?_⟩
      obtain ⟨m1, e⟩ := x.2 m c' t
      have O : Opened c'.p.ram := .inr ((sheet_mem lull_last).1 e.ram.1.mem).2
      obtain ⟨went, al, T, K⟩ := e.ram.2
      have low : 2880 ≤ Scroll.screen c'.p.ram := T.low
      have d := done (s0 := 0) lull_last x.1 t e O K (by omega) al
      exact ⟨m1, d.1, O, went, d.2⟩

/-! ## His place -/

/-- **`pace` is his place**, or that of the screen's edge, if he is there. -/
theorem pace_short {r : Ram} {n : Nat} (s : Stride.shown (hc r) = true) (low : 16 ≤ (hc r).L.toNat) (high : (hc r).L.toNat ≤ 3150) (hn : 806912 ≤ n) (h : placeR r < n) : pace r < n := by
  have w : (hc r).L < 0xFF03 := UInt16.lt_iff_toNat_lt.2 (by show _ < 65283; omega)
  obtain ⟨a, b, c, d⟩ := Wide.dist_shown s w low
  by_cases g : 1 ≤ Wide.dist r
  · have c := c (by omega)
    have := Wide.pace_gap (r := r) (by omega) w
    omega
  · have k : (hc r).D = 0 ∨ (hc r).D = 0xFFFF := by
      rcases Int.lt_or_le (Wide.dist r) 0 with n | n
      · exact .inr (d n)
      · exact .inl (UInt16.toNat_inj.1 (by have := c n; unfold Wide.gap at this; show _ = 0; omega))
    have e : ¬ ((hc r).D < 0x8000 ∧ 1 ≤ (hc r).D) := by rcases k with k | k <;> rw [k] <;> decide
    have s := (r 0x400).toNat_lt
    unfold Stride.pace Stride.q32
    rw [ite_eq_right e, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_add]
    simp only [UInt16.toNat_toUInt32, UInt8.toNat_toUInt32, show (hc r).sub = r 0x400 from rfl, show (256 : UInt32).toNat = 256 from rfl, show (1 : UInt32).toNat = 1 from rfl]
    omega

/-- **`Laid.hurts` from the class of everybody** (`FitW`, `Wide.Whole`): left of pixel 3152, anywhere on the screen. -/
theorem Laid.hurts_whole {p : Nat} (h : Laid c) (H : Hurts c.p.ram) (hB : c.p.ram 0x70B = 0 ∨ c.p.ram 0x70B = 1) (f : Steer.FitW c.p.ram) (W : Wide.Whole p c.p.ram) (hp : p ≤ 3226)
    (left : placeR c.p.ram < 806912) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Mapping c'.p.ram ∧ Opened c'.p.ram ∧ HurtWent c.p.ram c'.p.ram ∧
      (c'.p.ram 0x0E = 0xB ∧ c'.p.ram 0x756 = 0 ∨ Laid c' ∧ c'.p.ram 0x0E = 0xA ∧ pace c'.p.ram ≤ pace c.p.ram + 768) :=
  h.hurts H hB f.upright (pace_short f.shown f.low (by have := W.high; omega) (Nat.le_refl _) left)

/-! ## Any frame -/

/-- **One frame, whatever he is doing.** No premise is left; `Laid.goes` still asks for `Settled`. -/
theorem Laid.any (h : Laid c) (s : Settled c.p.ram ∧ c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0 ∨
      (Hurts c.p.ram ∧ (c.p.ram 0x70B = 0 ∨ c.p.ram 0x70B = 1) ∧ Upright c.p.ram ∧ pace c.p.ram < 806912) ∨ Lull.Lying c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Lasts c' := by
  rcases s with ⟨s, e8, z7, z⟩ | ⟨H, hB, u, p⟩ | l
  · have x := h.goes e8 z7 z s.poised s.inside s.lane
    exact ⟨x.1, fun m c' t => have ⟨one, M, O, k⟩ := x.2 m c' t; ⟨one, M, O, k.imp id fun k => k.imp id (·.1)⟩⟩
  · have x := h.hurts H hB u p
    exact ⟨x.1, fun m c' t => have ⟨one, M, O, _, k⟩ := x.2 m c' t; ⟨one, M, O, .inr (k.imp id (·.1))⟩⟩
  · have x := h.lies l
    exact ⟨x.1, fun m c' t => have ⟨one, M, O, k⟩ := x.2 m c' t; ⟨one, M, O, .inr (k.imp id (·.1))⟩⟩

#print axioms Laid.hurts
#print axioms Laid.hurts_whole
#print axioms Laid.any
end Smb.Level.Surface
