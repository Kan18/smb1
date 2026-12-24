import Smb.Level.Surface.LaidLast
import Smb.Level.Surface.RoverTick
import Smb.Level.Surface.PolePast

/-!
# What `Laid` says of the pole's columns, for a Mario of any size anywhere on the screen

The premises that the ticks near the pole ask for, from `Laid`, `Wide.Whole 3162` and his place. He is at most 240 pixels from the screen's left edge, so from pixel 3133 on that
is at 2893 or further, and the loader, 384 ahead of it, has drawn column 200 (`Opened.late` asks for 2880). Column 204, which the castle asks for, is drawn from 2915 on.

* `Laid.pole`: rows 0 to 12 around the pole: `Shaft`, `Straight`, `Base`. `Laid.ground`: with it `Steer.Ground`, the premise `map` of `Fit8` and `FitE`.
* `Laid.unbroken`: `Steer.Whole`, no gap in the pole, the premise `whole` of `rover_past`. It asks for one fact of the sheet by name, `PoleTold`.
* `Laid.ways`: the premise `ways` of `rover_tick` and `edge_rover`, from pixel 3009.5 to 3162.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Falling (Overhead Soled soles restRows headRows brows)
open PoleEnd

/-! ## The level's numbers, places in 1/256 pixel -/

namespace PoleEnd
/-- Pixel 3009.5: from here on `ways` needs nothing of the floor's columns. -/
abbrev begin_ : Nat := 770432
/-- Pixel 3133.5: from here on a frame can take him to the pole's columns. -/
abbrev mapped : Nat := 802176
/-- Pixel 3153.5: from here on he can be beside the pole behind the frame. -/
abbrev beside : Nat := 807296
/-- The pole's column in rows 0 to 9. -/
def poleRows : List UInt16 := (List.range 10).map fun q => (0x506 + 16 * q).toUInt16
theorem places_ : begin_ = 770432 ∧ mapped = 802176 ∧ beside = 807296 := ⟨rfl, rfl, rfl⟩
end PoleEnd

variable {c : Plan.Core} {r : Ram}

/-! ## Where the screen is -/

/-- He is at most 240 pixels from the screen's left edge, and the screen is on the way. -/
theorem Laid.edges (h : Laid c) (W : Wide.Whole lane c.p.ram) :
    0 < Scroll.screen c.p.ram ∧ Scroll.screen c.p.ram < 0xFF00 ∧ Scroll.screen c.p.ram ≤ place c.p.ram + 1 ∧ place c.p.ram ≤ Scroll.screen c.p.ram + 240 := by
  have num := numbers
  have l := W.low
  have u := W.high
  rw [← screen_left] at l u
  have s := shown_right h.seen (by omega) (by omega)
  exact ⟨by omega, by omega, s⟩

theorem place_floor (r : Ram) : 256 * place r ≤ placeR r ∧ placeR r < 256 * place r + 256 := by
  have := (r 0x400).toNat_lt
  rw [place_split]; unfold placeR; omega

/-! ## The map by the pole -/

/-- From pixel 3120 on the loader is behind the pole. -/
theorem Laid.openly (h : Laid c) (W : Wide.Whole lane c.p.ram) (lo : 3120 * 256 ≤ placeR c.p.ram) : Openly c.p.ram := by
  have e := h.edges W
  have p := place_floor c.p.ram
  exact h.opened.late h.timely.keel (by omega)

/-- **Rows 0 to 12 around the pole**, from pixel 3120 on. -/
theorem Laid.pole (h : Laid c) (W : Wide.Whole lane c.p.ram) (lo : 3120 * 256 ≤ placeR c.p.ram) : Shaft c.p.ram ∧ Straight c.p.ram ∧ Base c.p.ram :=
  have o := h.openly W lo
  ⟨o.pole.1, o.pole.2, o.base⟩

namespace PoleEnd
theorem area_cells : ((gAt last.G 0x754).sub (.set [0, 1]) && (gAt last.G 0x716).sub (.set [0]) && (gAt last.G 0x704).sub (.set [0]) && (gAt last.G 0x70E).sub (.set [0])) = true := by
  native_decide
end PoleEnd

/-- **The premise `map` of `Fit8` and `FitE`.** -/
theorem Laid.ground (h : Laid c) (W : Wide.Whole lane c.p.ram) (e8 : c.p.ram 0x0E = 8) (lo : mapped ≤ placeR c.p.ram) : Steer.Ground c.p.ram := by
  have num := places_
  obtain ⟨a, _, b⟩ := h.pole W (by omega)
  have m := (Entry.widen near_last_area h.ride.near.1).ram.mem
  have t := area_cells
  simp only [Bool.and_eq_true] at t
  obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
  have g {a : UInt16} {v : UInt8} (k : (gAt last.G a).sub (.set [v]) = true) : c.p.ram a = v := by simpa [VS.mem] using VS.sub_sound k (m.glob a)
  have size : c.p.ram 0x754 = 0 ∨ c.p.ram 0x754 = 1 := by simpa [VS.mem] using VS.sub_sound t1 (m.glob 0x754)
  exact ⟨b, a, by rcases size with e | e <;> rw [e] <;> decide, g t2, e8, ⟨g t3, g t4⟩⟩

/-! ## No gap in the pole -/

namespace PoleEnd
def toldBy (S : Bed.Sheet) : Bool := S.calls.all fun i => poleRows.all fun a => Map.tells (S.stateOf i ++ S.extra) (a, .set [0x24, 0x25])
theorem rows_all : ((List.range 0x800).all fun n => !(shaft n.toUInt16 && n.toUInt16 &&& 0xF == 6) || poleRows.contains n.toUInt16) = true := by native_decide
end PoleEnd

/-- **The sheet behind the pole has its column**: a tile of the pole in each of the rows 0 to 9, at every call of the loader. -/
def PoleTold : Prop := toldBy Open.lastSheet = true

/-- **The premise `whole` of `rover_past`**, from pixel 3120 on. -/
theorem Laid.unbroken (T : PoleTold) (h : Laid c) (W : Wide.Whole lane c.p.ram) (lo : 3120 * 256 ≤ placeR c.p.ram) : Steer.Whole c.p.ram := by
  intro a s six
  have lt : a < 0x800 := by unfold shaft at s; bv_decide
  have k := List.all_eq_true.1 rows_all a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 lt))
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at k
  simp only [s, six, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at k
  obtain ⟨e, i, hi, st⟩ := (h.openly W lo).sheet
  have m := Map.tells_mem (List.all_eq_true.1 (List.all_eq_true.1 T i hi) a k) fun x hx => (List.mem_append.1 hx).elim (st x) (e x)
  have m : c.p.ram a = 0x24 ∨ c.p.ram a = 0x25 := by simpa [VS.mem] using m
  rcases m with m | m <;> rw [m] <;> decide

/-! ## In front of the collision -/

/-- **The premise `ways`**, from pixel 3009.5 to 3162, for anyone on the screen. -/
theorem Laid.ways (h : Laid c) (W : Wide.Whole lane c.p.ram) (lo : begin_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < lane * 256) :
    ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Overhead q ∧ Soled q := by
  have num := numbers
  have num' := places_
  obtain ⟨e1, e2, e3, e4⟩ := h.edges W
  have p := place_floor c.p.ram
  refine fun q e a b => ⟨h.map.overhead_on e h.seen e1 e2 (by omega) (by omega), (h.map.soled_on (fun a ha => e a ?_) (by omega) (by omega) fun _ _ => by omega).1⟩
  simp only [Steer.lows, restRows, headRows, brows, soles, List.mem_append] at ha ⊢
  exact ha.elim (fun h => .inl (h.elim (fun h => .inl (.inr h)) .inr)) .inr

#print axioms Laid.ground
#print axioms Laid.unbroken
#print axioms Laid.ways
end Smb.Level.Surface
