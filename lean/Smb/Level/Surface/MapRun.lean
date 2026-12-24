import Smb.Level.Surface.MapFrame
import Smb.Level.Surface.MapHeadC
import Smb.Level.Surface.MapTailB
import Smb.Level.Surface.ApproachSized
import Smb.Level.Surface.MapEnds
import Smb.Level.Play.CalmFrame

/-!
# From normal control a frame keeps the map, with nothing left to check

`map_calm`: the checks of `mapped` that a frame from `$0E` = 8 needs. `Charted F n c` is what holds between two frames while the loader is at pixel 3276 or less, column 204:
the map, his place by `F`, at any size, and the loader and the screen. `Charted.next`: a run from there is safe, and it leads to

* `Charted F (n + 1)` again, or
* `Handed F (n + 1)`: the same, but the loader is at pixel 3277 to 3279, too far for one more frame of `mapped`; or
* `$0E` is not 8.

The first and the third are what `Carried.next` asks for; the second is where the area for the time near the pole has to start.
-/
namespace Smb.Level.Surface.Map
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Stride
open Smb.Bound.Sweep (Aligned)
open Smb.Bound.Opening33 (X)

theorem map_calm : mapped.Calm mapKit := ⟨map_first, map_gate, mapped_ext, map_low, map_tBack, map_h8⟩

theorem mapped_flags : idleFlags mapped = true := by native_decide

variable {F : Nat → X → Nat → Prop} {N n b l : Nat} {c : Plan.Core}

/-- **One frame from normal control**, at any size: from the first state of the frame to the next, with the map, his place and the loader's. -/
theorem map_loose (R : Runner 3155 N F) (hn : n < N) (he : Entry mapped.Between c) (h : Unjolted F n c.p.ram)
    (T : Truck True mapped.listEnd b 2683 l c.p.ram) (hb : b + 3 ≤ 3279) (hl : l + 3 < 0xFF00) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧
      Entry (fun r => mapped.Between r ∧ Mapped r ∧ UnjoltedOr F (n + 1) r ∧ Truck True mapped.listEnd (b + 3) 2683 (l + 3) r ∧ Sinks r) c' := by
  have x := map_calm.loose R hn he h T (fun _ => hb) hl
  rw [mapped_spec] at x
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨h1, e⟩ := x.2 m c' t
  exact ⟨h1, { e with ram := ⟨e.ram.1, mapped_of e.ram.1.mem, e.ram.2.1.1, e.ram.2.1.2, e.ram.2.2⟩ }⟩

/-- **The same in the form `Back`**: he has been interrupted before, and is 58 frames behind. -/
theorem map_back (hn : n ≤ 1301) (he : Entry mapped.Between c) (g : Hale c.p.ram) (h8 : c.p.ram 0x0E = 8) (h : Back n c.p.ram)
    (T : Truck True mapped.listEnd b 2683 l c.p.ram) (hb : b + 3 ≤ 3279) (hl : l + 3 < 0xFF00) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry (fun r => mapped.Between r ∧ Mapped r ∧
      (Hale r ∧ r 0x0E = 8 ∧ Back (n + 1) r ∨ r 0x0E ≠ 8) ∧ Truck True mapped.listEnd (b + 3) 2683 (l + 3) r ∧ Sinks r) c' := by
  have x := map_loose (behind58 (N := n + 1) (by omega)) (Nat.lt_succ_self n) he (h.unjolted g h8) T hb hl
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨h1, e⟩ := x.2 m c' t
  exact ⟨h1, { e with ram := ⟨e.ram.1, e.ram.2.1, e.ram.2.2.1.either.imp (fun u => ⟨u.hale, u.engine, u.back⟩) id, e.ram.2.2.2⟩ }⟩

/-! ## Between two frames -/

/-- Frame `n` begins, in normal control and with the map; the loader is `near`, at pixel `lo` to `hi`. -/
structure Course (lo hi : Nat) (F : Nat → X → Nat → Prop) (n : Nat) (c : Plan.Core) : Prop where
  entry : Entry mapped.Between c
  aligned : Aligned c
  map : Mapped c.p.ram
  run : Unjolted F n c.p.ram
  truck : Truck True mapped.listEnd hi 2683 (40 + 3 * n) c.p.ram
  from_ : lo ≤ ahead c.p.ram

/-- One more frame of `mapped` is allowed. -/
abbrev Charted := Course 0 3276
/-- The loader is about to draw column 205. -/
abbrev Handed := Course 3277 3279

theorem Charted.next (R : Runner 3155 N F) (hN : N ≤ 1302) (hn : n < N) (h : Charted F n c) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ (Charted F (n + 1) c' ∨ Handed F (n + 1) c' ∨ c'.p.ram 0x0E ≠ 8) := by
  have x := map_loose R hn h.entry h.run h.truck (Nat.le_refl _) (by omega)
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨m1, e⟩ := x.2 m c' t
  obtain ⟨b, mp, u, T, _⟩ := e.ram
  refine ⟨m1, ?_⟩
  rcases u.either with u | u
  · have e' : Entry mapped.Between c' := { e with ram := b }
    have a : Aligned c' := e.aligned x.1 t (flags_a5 mapped_flags b.mem)
    have hi : Scroll.screen c'.p.ram ≤ 40 + 3 * (n + 1) := by have := T.high; omega
    by_cases le : ahead c'.p.ram ≤ 3276
    · exact .inl ⟨e', a, mp, u, ⟨fun i => ⟨(T.load i).1, le⟩, T.lead, T.low, hi⟩, Nat.zero_le _⟩
    · exact .inr (.inl ⟨e', a, mp, u, ⟨T.load, T.lead, T.low, hi⟩, by omega⟩)
  · exact .inr (.inr u)

/-- The base map holds there once the loader has drawn that far, and so on: a `Course` is still one of `near`. -/
theorem Course.near {lo hi : Nat} (h : Course lo hi F n c) : Entry near.Between c := h.entry.widen mapped_near

/-! ## Where the loader is when it is handed over -/

/-- Outside the states 73 to 80 the loader stands at pixel 3232 or before it, or at 3296. -/
theorem other_rows : ((List.range (lastState + 1)).all fun i => ([0x71F, 0x725, 0x726] : List UInt16).all (fun a => tells (own i) (a, .set [value i a])) &&
    (let p := 16 * (16 * (value i 0x725).toNat + (value i 0x726).toNat + if value i 0x71F = 0 then 0 else if (value i 0x71F).toNat ≤ 4 then 1 else 2)
     decide (73 ≤ i ∧ i ≤ 80) || decide (p ≤ 3232) || decide (3296 ≤ p))) = true := by native_decide
theorem base_rows : ((List.range 0x800).all fun a => !(footing a.toUInt16 && decide (a < 0x5B0)) || (List.range (lastState + 1)).all fun i => decide (i < 65) ||
    tells (own i ++ (tiles i).filter (·.1 < 0x5B0)) (a.toUInt16, .set [poleMap a.toUInt16])) = true := by native_decide

/-- **At the handover 73 to 80 calls are done**: columns 196 to 202 are drawn, column 204 is not (call 80 draws it), so `Clear` does not hold yet.
**Open:** `s`, that at most 35 pixels were scrolled since the last pair of columns was begun. `mapped` leaves `$73D` free, so nothing here gives it. -/
theorem Course.calls (h : Handed F n c) (s : (c.p.ram 0x73D).toNat ≤ 35) : ∃ i, 73 ≤ i ∧ i ≤ 80 ∧ Known (own i ++ (tiles i).filter (·.1 < 0x5B0)) c.p.ram := by
  obtain ⟨i, hi, k⟩ := h.map
  have k : Known (own i ++ (tiles i).filter (·.1 < 0x5B0)) c.p.ram := k
  have e := List.all_eq_true.1 other_rows i (List.mem_range.2 (Nat.lt_succ_of_le hi))
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
  have v (x : UInt16) (hx : x ∈ ([0x71F, 0x725, 0x726] : List UInt16)) : c.p.ram x = value i x := by
    simpa [VS.mem] using tells_mem (e.1 x hx) (fun d hd => k d (List.mem_append_left _ hd))
  have e2 := e.2
  rw [← v 0x71F (by decide), ← v 0x725 (by decide), ← v 0x726 (by decide)] at e2
  have a := h.from_; have b := (h.truck.load trivial).2
  unfold ahead rest Smb.Sum.column at a b
  rcases e2 with (e2 | e2) | e2
  · exact ⟨i, e2.1, e2.2, k⟩
  · omega
  · omega

/-- The pole, its base block and the empty cells next to it stand there: `Base` but for the floor, of which `mapped` does not speak. -/
theorem Course.base (h : Handed F n c) (s : (c.p.ram 0x73D).toNat ≤ 35) (a : UInt16) (ha : footing a = true) (low : a < 0x5B0) : c.p.ram a = poleMap a := by
  obtain ⟨i, h1, h2, k⟩ := h.calls s
  have lt : a < 0x800 := by bv_decide
  have t := List.all_eq_true.1 base_rows a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 lt))
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at t
  have low' : a.toNat < 0x5B0 := UInt16.lt_iff_toNat_lt.1 low
  simp only [ha, low', decide_true, Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
  have t := tells_mem ((t i (List.mem_range.2 (by unfold lastState; omega))).resolve_left (by omega)) k
  simpa [VS.mem] using t

/-- The screen is at pixel 2893 or more there. -/
theorem Course.screen (h : Handed F n c) : 2893 ≤ Scroll.screen c.p.ram := by
  have := h.from_; have := h.truck.lead trivial; unfold Lead at *; omega

/-- **When he can be 'Open' or 'Back'**: in either, frame `n` starts in `Unjolted`, which is what `Course.run` asks for. -/
theorem run_of_before (h : Before F n c.p.ram) (h8 : c.p.ram 0x0E = 8) : Unjolted F n c.p.ram ∨ Unjolted Behind58 n c.p.ram := h.unjolted h8

/-- He comes out of the exit pipe `Unjolted` at any size, not 58 frames behind: `Back` is only possible after an interruption. -/
theorem risen_ahead (far : 2614 * 256 ≤ pace c.p.ram) : ¬ Back 1031 c.p.ram := by
  intro b; have := b.pot; unfold Pot at this; omega

#print axioms map_loose
#print axioms map_back
#print axioms Charted.next
#print axioms Course.calls
#print axioms Course.base
end Smb.Level.Surface.Map
