import Smb.Level.Surface.PerchTick
import Smb.Level.Surface.LaidReady
import Smb.Level.Surface.SoledNear

/-!
# A hurt Mario's heights: up to control again, in the form of `Common.Heights`

* `Poise.hit`, the tick that hits him, is in `PerchHit`.
* `Poise.ready`: `Readied`, what `Laid.readied` asks for. `Poise.stood`: a frame in which he lies, or a paused one. `Poise.wait` is in `PerchHeights`.
* `poise_map`: `poise_tick` with the map as it is carried (`Mapping`, `Hills`).
* `Poise.woke`: he is in control again, with his cells as they were: `Rove`, or a jump is still waiting (`Primed`). The second is not excluded: the picture shrinks for up to 40 frames, from `$747` = `$F0` on, and control
  comes at `$C8`. `Perch.walks` is the frame after it: `Grounded` again.
-/
namespace Smb.Level.Surface.Perched
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon
open Smb.Level.Surface.Falling (Aloft)
open Smb.Level.Surface.Arcs (Arc Hills)
open Smb.Level.Surface.Steer (Rove Pulled)
open Smb.Level.Play.Shrink (Paused)
open Smb.Level.Play.Ache (Aches)
open Smb.Bound.SpeedLink (hc)

variable {K n w : Nat} {r r' q : Ram} {c c' : Plan.Core}

/-! ## The level's numbers, in 256ths of a pixel -/

/-- Pixel 3132. -/
local notation "far" => (801792 : Int)
/-- Pixel 3036 (`Short.wall`). -/
local notation "pushed" => (777216 : Int)
/-- Pixel 3020, as in `Lifted`. -/
local notation "stomped" => (773120 : Int)
/-- Pixel 3150: `Rove.near`. -/
local notation "nearFrom" => (806400 : Int)

/-! ## While he lies -/


/-- **A frame that leaves him alone.** -/
theorem Poise.stood (h : Poise K n r) (s : Idle.Stood r r') : Poise K n r' := h.same fun i hi => s.cells i ((by decide : ∀ i ∈ poiseL, i ∈ Idle.standing) i hi)

/-! ## Where he is behind his routine -/

private theorem cell_b0 {y m : UInt8} (h : 0xB0 ≤ y) (k : cat y m < 0xB100) : y = 0xB0 := by unfold cat at k; bv_decide

/-- **`Readied`**: `Upright.ahead` and `Upright.stays` with `Perch` for `Grounded`. -/
theorem _root_.Smb.Level.Surface.Soon.Perch.ready (P : Perch K r) (al : Aloft r) (hale : Hale r) (ne : r 0x0E ≠ 0x0B ∧ r 0x0E ≠ 7) (land : r 0x74E ≠ 0) : Readied r := by
  constructor
  · intro size c d w st
    have dl (i : UInt16) (hi : i ∈ ([0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0x0E, 0x70B, 0x74E] : List UInt16)) : c i = r i :=
      w i (by revert i; decide) (by revert i; decide) (by revert i; decide)
    have gc := (Drift.of_same (r := r) (r' := c) fun a ha => w a (by revert a; decide) (by revert a; decide) (by revert a; decide)).hale hale
    have S : Play.Steer c := ⟨(dl _ (by decide)).trans size, gc.firm.edge, gc.firm.shown, gc.firm.speed, gc.firm.falls⟩
    have st' := st.freed S (by rw [dl 0x0E (by decide)]; exact ne)
    have g' := (freed_drift c).hale gc
    have fl (i : UInt16) (hi : i ∈ ([0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0x70B, 0x74E] : List UInt16)) : freed c i = r i :=
      (freed_same c (by revert i; decide)).trans (dl i (by revert i; decide))
    have fa : airOf (freed c) = airOf r := airOf_congr fun i hi => fl i (by revert i; decide)
    have fb : freed c 0xB5 = r 0xB5 := fl _ (by decide)
    have fs : freed c 0x1D = r 0x1D := fl _ (by decide)
    have al' : Aloft (freed c) := al.kept (fun i hi => fl i (by revert i; decide)) (.inl fs)
    have pg : freed c 0xB5 ≤ 1 := by rw [fb]; exact P.page
    have foot (o : freed c 0xB5 = 1) : Grounded (freed c) ∨ Stuck (freed c) ∨ freed c 0x1D = 1 ∧ ∃ xa, airOf (freed c) = leap 0xB000 xa := by
      rw [fs, fa]
      rcases P.foot (fb.symm.trans o) with g | g | g
      · exact .inl ⟨by rw [fs, fa]; exact g.air, by rw [fs, fa]; exact g.floor⟩
      · exact .inr (.inl ⟨by rw [fs]; exact g.up, by rw [fa]; exact g.low, by rw [fa]; exact g.high, by rw [fa]; exact g.still⟩)
      · exact .inr (.inr ⟨g.up, g.air⟩)
    have z' : freed c 0x70B = 0 := (fl _ (by decide)).trans size
    have ag := st'.agree (steady st'.dry ⟨z', g'.firm.edge, g'.firm.shown, g'.firm.speed, g'.firm.falls⟩)
    have low (o : freed c 0xB5 = 1) : cat (freed c 0xCE) (freed c 0x416) < 0xB100 := by
      show (airOf (freed c)).p < 0xB100
      rw [fa]; exact perch_low P (fb.symm.trans o)
    have rng : 0x800000 ≤ tall (freed c) ∧ tall (freed c) < 0x81B100 := by
      by_cases o : freed c 0xB5 = 1
      · exact Bed.page_one o (low o)
      · exact ⟨(Bed.page_low pg o).1, UInt32.lt_trans (Bed.page_low pg o).2 (by decide)⟩
    have near : Near24 (tall (freed c)) (tall (freed d)) := by
      have := tall_move st'.dry (freed_does c) g'.firm.falls.state (vok_byte g'.firm.falls.speed) (UInt32.le_trans (by decide) rng.1) (UInt32.le_trans (UInt32.le_of_lt rng.2) (by decide))
      rwa [← tall_congr (r := moveRam (freed c)) (r' := freed d) fun i hi => ag i (by revert i; decide)] at this
    have back (a : UInt16) (ha : a ≠ 0x0E) : freed d a = d a := freed_same d ha
    have zero (e : freed d 0xB5 = 0) : ∃ l ∈ Bed.heights, ∀ x ∈ l, x.2.mem (d x.1) = true :=
      ⟨_, List.mem_cons_self, fun x hx => by rw [List.mem_singleton.1 hx]; simp [VS.mem, ← back 0xB5 (by decide), e]⟩
    by_cases one : freed d 0xB5 = 1
    rotate_left
    · rcases Bed.page_near rng.1 rng.2 near with e | e | e
      · exact zero e
      · exact ⟨_, List.mem_cons_self, fun x hx => by rw [List.mem_singleton.1 hx]; simp [VS.mem, ← back 0xB5 (by decide), e]⟩
      · exact absurd e one
    have Sk : Sink (freed c) (freed d) := ⟨st'.dry, freed_does c, g'.firm.falls.state, vok_byte g'.firm.falls.speed, ag, pg, by rw [one]; decide⟩
    have mv (o : freed c 0xB5 = 1) : Strolls (freed c) :=
      ⟨st'.dry, freed_does c, o, by rw [fl 0x74E (by decide)]; exact land, g'.firm.falls, fun z => (al'.row z).1, g'.firm.speed⟩
    obtain ⟨m1, m2⟩ := moved_low foot Sk mv al'.toAiry one
    have eC := back 0xCE (by decide)
    have e9 := back 0x9F (by decide)
    have e : d 0xB5 = 1 := (back _ (by decide)).symm.trans one
    by_cases l : d 0xCE < 0xB0
    · refine ⟨Bed.aboveC, by simp [Bed.heights], fun x hx => ?_⟩
      simp only [Bed.aboveC, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [VS.mem, e]
      · exact mem_bytes.2 (decide_eq_true l)
    · have up : 0xB0 ≤ d 0xCE := UInt8.not_lt.1 l
      have hi : d 0xCE ≤ 0xB4 := by rw [← eC]; exact cat_b5 _ _ m1
      have dn : d 0x9F < 0x80 := by
        rw [← e9, ← (cat_lt (freed d 0x9F) (freed d 0x433)).2.2.2]
        exact m2 (by show 0xB000 ≤ cat _ _; rw [(cat_ge (freed d 0xCE) (freed d 0x416)).2.2.2.1, eC]; exact up)
      refine ⟨Bed.sunkC, by simp [Bed.heights], fun x hx => ?_⟩
      simp only [Bed.sunkC, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · simp [VS.mem, e]
      · have : d 0xCE = 0xB0 ∨ d 0xCE = 0xB1 ∨ d 0xCE = 0xB2 ∨ d 0xCE = 0xB3 ∨ d 0xCE = 0xB4 := by generalize d 0xCE = x at *; bv_decide
        simpa [VS.mem] using this
      · exact mem_bytes.2 (decide_eq_true dn)
  · intro _ c d w st
    have dl (i : UInt16) (hi : i ∈ ([0xB5, 0xCE, 0x1D] : List UInt16)) : c i = r i := w i (by revert i; decide) (by revert i; decide) (by revert i; decide)
    have ag := st.agree (by rw [dl 0x1D (by decide)]; exact al.state)
    have e5 : d 0xB5 = r 0xB5 := (ag _ (by decide)).trans ((size_vert c _ (by decide)).trans (dl _ (by decide)))
    have eC : d 0xCE = r 0xCE := (ag _ (by decide)).trans ((size_vert c _ (by decide)).trans (dl _ (by decide)))
    rcases Steer.byte_two P.page with z | o
    · exact ⟨Bed.skyC, by simp [Rest.stands], fun x hx => by rw [List.mem_singleton.1 hx]; simp [VS.mem, e5, z]⟩
    by_cases l : r 0xCE < 0xB0
    · refine ⟨Bed.aboveC, by simp [Rest.stands], fun x hx => ?_⟩
      simp only [Bed.aboveC, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [VS.mem, e5, o]
      · exact mem_bytes.2 (by rw [eC]; exact decide_eq_true l)
    · have := cell_b0 (UInt8.not_lt.1 l) (perch_low P o)
      refine ⟨Rest.firmC, by simp [Rest.stands], fun x hx => ?_⟩
      simp only [Rest.firmC, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [VS.mem, e5, o]
      · simp [VS.mem, eC, this]

/-- The same from `Poise`. -/
theorem Poise.ready (P : Poise K n r) (hale : Hale r) (ne : r 0x0E ≠ 0x0B ∧ r 0x0E ≠ 7) (land : r 0x74E ≠ 0) : Readied r := P.perch.ready P.aloft hale ne land

/-! ## The frames in which his routine runs, with the map as it is carried -/

private theorem rest_in : ∀ a ∈ Falling.restRows, a ∈ Mapped.blocks := by native_decide
private theorem lows_in : ∀ a ∈ Steer.lows, a ∈ Mapped.blocks := by native_decide

open Stride in
/-- `Area.rolls` with the map as it is carried. -/
theorem rolls_map {A : Area} (hA : A.fitsClock = true) (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (z : Aches c.p.ram) (hw : w ≤ 65000) (W : Wide.Whole w c.p.ram) (M : Mapping c.p.ram) (hi : placeR c.p.ram < far) :
    2048 ≤ placeR c.p.ram ∧ Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry (fun r => passing.Between r ∧ Rolled c.p.ram r) c' := by
  have low := W.low; have high := W.high
  have scr := M.screen
  have wo : Scroll.screen c.p.ram < 0xFF00 := by rw [screen_left]; omega
  have near := (shown_right W.hale.firm.shown (by omega) wo).2
  have right := (shown_right W.hale.firm.shown (by omega) wo).1
  rw [place_split] at near right
  have sub := (c.p.ram 0x400).toNat_lt
  refine ⟨by unfold placeR; omega, Area.rolls hA he t h0 h100 z hw W fun q e a b l => ⟨M.overhead_on (fun i hi => e i (rest_in i hi)) W.hale.firm.shown (by omega) wo (by omega) (by omega),
    (M.soled_near (fun i hi => e i (lows_in i hi)) (by rw [← screen_left] at l; omega) (by omega) (by unfold placeR at b ⊢; omega)).1⟩⟩

open Stride in
/-- **One tick while he is hurt and his routine runs** (`$747` from `$F0` to `$CA`), at any size, `$70B` = 0 or 1, anywhere on the screen left of pixel 3132. -/
theorem poise_map {A : Area} (hA : A.fitsClock = true) (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0) (h100 : 100 ≤ count c.p.ram)
    (z : Aches c.p.ram) (hw : w ≤ 65000) (W : Wide.Whole w c.p.ram) (land : c.p.ram 0x74E ≠ 0) (P : Poise K n c.p.ram) (M : Mapping c.p.ram) (hl : Hills c.p.ram)
    (hi : placeR c.p.ram < far) (E : Edged c.p.ram)
    (wall : c.p.ram 0x70B = 1 → placeR c.p.ram < pushed) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ c'.p.ram 0x791 = c.p.ram 0x791 ∧
      (c'.p.ram 0x0E = 0xA → Edged c'.p.ram ∧ (Late c.p.ram → Late c'.p.ram ∧ (Short n c.p.ram → Short (n + 1) c'.p.ram ∧ Tight n c.p.ram c'.p.ram)) ∧
        ∃ d ≤ 2, Poise (K + d) (n + 1) c'.p.ram ∧ (Unstuck c'.p.ram ∨ Paused c.p.ram c'.p.ram) ∧ (d = 0 ∨ c.p.ram 0x70B = 1 ∧ placeR c.p.ram < placeR c'.p.ram)) := by
  have low := W.low; have high := W.high
  have scr := M.screen
  have wo : Scroll.screen c.p.ram < 0xFF00 := by rw [screen_left]; omega
  have near := (shown_right W.hale.firm.shown (by omega) wo).2
  have right := (shown_right W.hale.firm.shown (by omega) wo).1
  rw [place_split] at near right
  have sub := (c.p.ram 0x400).toNat_lt
  exact poise_tick hA he t h0 h100 z hw W land P E hl (by unfold placeR; omega) hi wall fun q e a b l => ⟨M.overhead_on (fun i hi => e i (rest_in i hi)) W.hale.firm.shown (by omega) wo (by omega) (by omega),
    (M.soled_near (fun i hi => e i (lows_in i hi)) (by rw [← screen_left] at l; omega) (by omega) (by unfold placeR at b ⊢; omega)).1⟩

/-! ## Control again -/

/-- **He is in control again**, with his cells as they were, short of pixel 3150: `Rove`, or a jump is still waiting. `off`: no wall has pushed him, or he is left of pixel 3020. `u`: his routine has run since the hit. -/
theorem Poise.woke (P : Poise K n r) (off : K = 0 ∨ placeR r' < stomped) (u : Unstuck r) (k : ∀ i ∈ poiseL, r' i = r i) (short : placeR r' < nearFrom) :
    Aloft r' ∧ Arc n r' ∧ Pulled r' ∧ (Rove r' ∨ Primed r') := by
  have Q := P.same k
  refine ⟨Q.aloft, Q.arc, Q.pulled, ?_⟩
  have b : r' 0xB5 = r 0xB5 := k _ (by decide)
  have a : airOf r' = airOf r := airOf_congr fun i hi => k i (by revert i; decide)
  have s : r' 0x1D = r 0x1D := k _ (by decide)
  by_cases p : Primed r'
  · exact .inr p
  refine .inl (Q.perch.rove (fun one => ?_) (off.imp (by rintro rfl; rfl) id) short)
  rcases u (b.symm.trans one) with g | g
  · exact ⟨by rw [s, a]; exact g.air, by rw [s, a]; exact g.floor⟩
  · refine absurd ⟨s.trans g.up, by rw [a]; exact g.air, ?_, (k _ (by decide)).trans g.gap⟩ p
    rw [k 0x708 (by decide), k 0xCE (by decide)]; exact g.origin

#print axioms Poise.ready
#print axioms poise_map
#print axioms Poise.woke
end Smb.Level.Surface.Perched
