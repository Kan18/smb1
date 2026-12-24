import Smb.Level.Surface.LaidHurt

/-!
# `Laid` over the last ten pixels before the pole

From pixel 3152.5 on he can take hold of the pole in one frame, and the frame is one of `last`, not of `near`. But the two areas differ in `$0E`, `$1D` and `$746` alone, so behind a
frame with `$0E` = 8 the state is one of `near` again (`near_again`): **`Laid` itself holds up to pixel 3162**, and no other class is needed. That goes for a step back to the left too.

* `Laid.ends`: a tick from normal control at pixel 3152.5 or behind it, at any size. The map is kept however it ends; `Laid` if `$0E` is 8.
* `Laid.tick`: the same from any place left of pixel 3162.

Four facts are asked for by name. Of the map: `OpenedNext`: a tick keeps `Opened` and the loader in time; `OpenedDry`: with `Opened` no tile is a coin's (`dry_but`: that is so but for the eight
cells of `lowRow`); `GoesUp`: `Laid.goes` for whoever is on the screen. Of him: `AtPole`: a frame in `last` leaves him `Whole`, if `$0E` is 8 behind it.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)

/-! ## The level's numbers -/

namespace PoleEnd
/-- Pixel 3152.5, in 1/256: `Laid.goes` ends here. -/
abbrev from_ : Nat := 807040
/-- Behind this pixel nobody is in normal control: he has taken hold of the pole. -/
abbrev lane : Nat := 3162
/-- Row 12 of the columns 184 to 191, which the sheets do not have. -/
def lowRow : List UInt16 := (List.range 8).map fun m => (0x698 + m).toUInt16
/-- For `omega`, which does not look through the names. -/
theorem numbers : from_ = 807040 ∧ lane = 3162 := ⟨rfl, rfl⟩
end PoleEnd
open PoleEnd

variable {c c' : Plan.Core} {r : Ram}

/-! ## What is asked for by name -/

/-- **In normal control, and on the screen or a pixel beside it.** `Inside` is not asked for. -/
structure Strolling (r : Ram) : Prop where
  upright : Upright r
  hale : Hale r
  does : r 0x0E = 8
  free : r 0x747 = 0
  size : r 0x70B = 0

/-- A tick keeps `Opened` and the loader in time, up to pixel 3170.5. -/
def OpenedNext : Prop := ∀ {c : Plan.Core}, Entry last.Between c → Opened c.p.ram → Keel 0 c.p.ram → Strolling c.p.ram → Stride.pace c.p.ram ≤ 811648 →
  ∀ m c', Tick oneOne c m c' → m = 1 ∧ Opened c'.p.ram ∧ Keel 0 c'.p.ram
/-- No tile that the loader has drawn is a coin's. -/
def OpenedDry : Prop := ∀ {r : Ram}, Opened r → Dry r
/-- `Laid.goes` without `Inside`: before pixel 3152.5. -/
def GoesUp : Prop := ∀ {c : Plan.Core}, Laid c → Strolling c.p.ram → Stride.pace c.p.ram < from_ →
  Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Mapping c'.p.ram ∧ Opened c'.p.ram ∧ (Down c'.p.ram ∨ c'.p.ram 0x0E = 0xB ∧ c'.p.ram 0x756 = 0 ∨ Laid c' ∧ Whole c'.p.ram)
/-- A frame of normal control in `last` with the scroll open: he is `Whole` behind it if he is still in normal control, and the screen does not go back. -/
def AtPole : Prop := ∀ {c : Plan.Core}, Entry last.Between c → Wide.Whole lane c.p.ram → c.p.ram 0x0E = 8 → c.p.ram 0x747 = 0 → c.p.ram 0x70B = 0 → c.p.ram 0x723 = 0 →
  c.p.ram 0x746 = 0 → placeR c.p.ram < lane * 256 → 2683 ≤ Scroll.screen c.p.ram →
  Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry last.Between c' ∧
    (c'.p.ram 0x0E = 8 → placeR c'.p.ram < lane * 256 → Wide.Whole lane c'.p.ram ∧ Scroll.screen c.p.ram ≤ Scroll.screen c'.p.ram)

namespace PoleEnd
def dryOf (S : Bed.Sheet) : Bool := Due.tileCells.all fun a => lowRow.contains a || S.extra.any fun d => d.1 == a && !d.2.mem 0xC2
theorem dry_sheets : (dryOf Open.soonSheet && dryOf Open.lastSheet) = true := by native_decide
theorem dry_sheet {S : Bed.Sheet} (t : dryOf S = true) (h : S.Holds r) : ∀ a ∈ Due.tileCells, a ∉ lowRow → r a ≠ 0xC2 := by
  intro a ha n e
  have k := List.all_eq_true.1 t a ha
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, n, false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at k
  obtain ⟨d, hd, rfl, v⟩ := k
  have := h.1 d hd
  rw [e, v] at this; cases this
end PoleEnd

/-- **`Opened` says it already of all tiles but those of `lowRow`.** -/
theorem dry_but (h : Opened r) : ∀ a ∈ Due.tileCells, a ∉ lowRow → r a ≠ 0xC2 := by
  have t := dry_sheets
  rw [Bool.and_eq_true] at t
  exact h.elim (dry_sheet t.1) (dry_sheet t.2)

/-! ## Back from `last` to `near` -/

theorem near_play : (gAt near.G 0x0E).mem 8 = true := by native_decide

/-- **In normal control a state of `last` is one of `near`.** -/
theorem near_again (E : Entry last.Between c) (e8 : c.p.ram 0x0E = 8) (st : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (task : c.p.ram 0x746 = 0) : Entry near.Between c := by
  obtain ⟨b, g, l⟩ := near_but E.ram.mem st task
  refine { E with ram := ⟨⟨b, fun a => ?_, l⟩, E.ram.two, E.ram.decimal⟩ }
  by_cases e : a = 0x0E
  · rw [e, e8]; exact near_play
  · exact g a e

/-- At pixel 3152.5 or behind it the screen is where `near` begins, or further. -/
theorem Laid.far (h : Laid c) (W : Wide.Whole lane c.p.ram) (lo : from_ ≤ placeR c.p.ram) : 2683 ≤ Scroll.screen c.p.ram := by
  have num := numbers
  rcases h.ride with ⟨g, load, _⟩ | g
  · exfalso
    have gap := h.timely.keel.gap
    have l := load.2
    have w := W.low
    rw [← screen_left] at w
    have s := shown_right h.seen (by omega) (by omega)
    rw [place_split] at s
    have := (c.p.ram 0x400).toNat_lt
    unfold placeR at lo
    omega
  · exact g.low

/-! ## The tick -/

/-- **What is asked of him**, in normal control. -/
structure Heading (c : Plan.Core) : Prop where
  laid : Laid c
  whole : Wide.Whole lane c.p.ram
  untouched : Untouched c.p.ram
  does : c.p.ram 0x0E = 8
  free : c.p.ram 0x747 = 0
  size : c.p.ram 0x70B = 0
  /-- The scroll is not locked: nobody has touched the pole. -/
  lock : c.p.ram 0x723 = 0
  upright : Upright c.p.ram
  left : placeR c.p.ram < lane * 256

theorem Heading.strolls (h : Heading c) : Strolling c.p.ram := ⟨h.upright, h.laid.hale, h.does, h.free, h.size⟩
/-- With `Whole` the place on the screen is the place in the level, near the pole. -/
theorem Heading.pace (h : Heading c) {n : Nat} (hn : 806912 ≤ n) (l : placeR c.p.ram < n) : Stride.pace c.p.ram < n :=
  pace_short h.laid.seen (by have := h.whole.low; omega) (by have := h.whole.high; have := numbers; omega) hn l

/-- **A tick from pixel 3152.5 on.** The map is kept however it ends, and in normal control short of pixel 3162 he is `Laid` again, wherever he is. -/
theorem Laid.ends (P : AtPole) (N : OpenedNext) (D : OpenedDry) (h : Heading c) (lo : from_ ≤ placeR c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry last.Between c' ∧ Mapping c'.p.ram ∧ Opened c'.p.ram ∧ Untouched c'.p.ram ∧
      (c'.p.ram 0x0E = 8 → placeR c'.p.ram < lane * 256 → Laid c' ∧ Wide.Whole lane c'.p.ram) := by
  have num := numbers
  have L := h.laid
  have E : Entry last.Between c := Entry.widen near_last_area L.ride.near.1
  have far := L.far h.whole lo
  obtain ⟨safe, x⟩ := P E h.whole h.does h.free h.size h.lock h.untouched.task h.left far
  refine ⟨safe, fun m c' t => ?_⟩
  obtain ⟨m1, E', k⟩ := x m c' t
  obtain ⟨_, O, K⟩ := N E L.opened L.timely.keel h.strolls (by have := h.pace (n := lane * 256) (by decide) h.left; omega) m c' t
  have T : Timely c'.p.ram := ⟨K, D O⟩
  have busy : ¬ Busy c.p.ram := by unfold Busy; rw [h.does]; decide
  have U := Area.untouched_next last_fits E h.untouched busy t E'.ram.mem.base.2.1
  refine ⟨m1, E', O.mapping T, O, U, fun e8 left => ?_⟩
  obtain ⟨W, e⟩ := k e8 left
  have s' := screen_left c'.p.ram
  have high := W.high
  exact ⟨⟨.second ⟨near_again E' e8 W.hale.firm.falls.state U.task, E'.aligned safe t (by simpa [VS.mem] using VS.sub_sound last_flags (E'.ram.mem.glob 0x1FD)), W.hale, by omega, by omega⟩, T, O⟩, W⟩

/-- **A tick from normal control anywhere left of pixel 3162**, at any size. -/
theorem Laid.tick (G : GoesUp) (P : AtPole) (N : OpenedNext) (D : OpenedDry) (h : Heading c) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Mapping c'.p.ram ∧ Opened c'.p.ram ∧ (c'.p.ram 0x0E = 8 → placeR c'.p.ram < lane * 256 → Laid c') := by
  have num := numbers
  by_cases lo : from_ ≤ placeR c.p.ram
  · obtain ⟨safe, x⟩ := Laid.ends P N D h lo
    exact ⟨safe, fun m c' t => have ⟨m1, _, M, O, _, k⟩ := x m c' t; ⟨m1, M, O, fun e8 left => (k e8 left).1⟩⟩
  · obtain ⟨safe, x⟩ := G h.laid h.strolls (h.pace (by decide) (by omega))
    refine ⟨safe, fun m c' t => ?_⟩
    obtain ⟨m1, M, O, k⟩ := x m c' t
    refine ⟨m1, M, O, fun e8 _ => ?_⟩
    rcases k with (e | e) | e | k
    · rw [e8] at e; exact absurd e (by decide)
    · rw [e8] at e; exact absurd e (by decide)
    · rw [e8] at e; exact absurd e.1 (by decide)
    · exact k.1

#print axioms dry_but
#print axioms near_again
#print axioms Laid.ends
#print axioms Laid.tick
end Smb.Level.Surface
