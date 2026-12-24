import Smb.Level.Play.DrawingFrame
import Smb.Level.Surface.VoidSet

/-!
# `Drawing.next`: whatever he does, the drawn cells stay

The first halves of a frame by what he does (`Void.Ways`, for any area `A`): normal control, hurt and moving, hurt while his size changes, hurt and lying. `Drawing.Checks`: the checks of these in `A` with the cells of `D` followed.
`Ways.Mode`: what he does, and where he is behind his routine. **`Drawing.next`**: a tick from any of them has `Keeps`, and the second area's memory condition behind it.
Nothing here is about one level: `A`, `W`, `D` and the bands of `K` are parameters.
-/
namespace Smb.Level.Surface.Void
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed

/-- Behind his routine he is in one of the bands. -/
structure Ways.Banded {A : Area} (K : Ways A) (r : Ram) : Prop where
  plays : r 0x0E = 8 → r 0x70B = 0 → Promised K.bands r
  moves : r 0x0E = 0xA → r 0x70B = 0 → ∀ x y, Play.Ready r x → Play.Stepped x y → ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true
  sizes : r 0x0E = 0xA → r 0x70B = 1 → ∀ x y, Play.Ready r x → Sizing x y → ∃ l ∈ K.bands, ∀ d ∈ l, d.2.mem (y d.1) = true
/-- Normal control, or hurt. -/
def Mode (r : Ram) : Prop := r 0x0E = 8 ∧ r 0x747 = 0 ∧ r 0x70B = 0 ∨ Aching r
/-- With one band that says nothing. -/
theorem Ways.Banded.free {A : Area} {K : Ways A} {r : Ram} (h : [] ∈ K.bands) : K.Banded r :=
  ⟨fun _ _ _ _ _ _ => ⟨[], h, fun _ k => nomatch k⟩, fun _ _ _ _ _ _ => ⟨[], h, fun _ k => nomatch k⟩, fun _ _ _ _ _ _ => ⟨[], h, fun _ k => nomatch k⟩⟩
end Smb.Level.Surface.Void

namespace Smb.Level.Play.Drawing
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Surface Smb.Level.Surface.Bed Smb.Level.Surface.Void

variable {D : Drawing} {W A : Area} {F : D.Frame W} {K : Ways A} {r x y : Ram} {c : Plan.Core}

theorem Frame.same_eq (F : D.Frame W) (h : y = x) : D.Same x y := F.same_of fun _ _ => by rw [h]

/-- One first half, with the cells followed. -/
def Frame.half (F : D.Frame W) (A : Area) (h : String) (js : List (Station A)) (m : Follow) (st : Cells) : Bool :=
  A.tripOk h (some (0xAEF6, F.mids)) none (D.with_ F.quiet m) (cuts2 (js.map F.lift)) [gateBox (st ++ F.quiet)] []
/-- The cells known at the start are enough, and the stations write none of the followed ones. -/
def Frame.listsOk (F : D.Frame W) : Bool :=
  [st8, stSmart 0, stSmart 1].all (fun st => ((D.with_ F.quiet poised).cells ++ (st ++ F.quiet).map (·.1)).all F.firsts.contains) &&
  Ways.lain.all (fun d => ((D.with_ F.quiet waiting).cells ++ (stLull d ++ F.quiet).map (·.1)).all F.firsts.contains) &&
  F.cells.all fun a => decide (a < 0x800) && !inRanges moveRanges a && a != 9 && a != 0x747

/-- **The checks of the first halves in `A`.** -/
structure Checks (F : D.Frame W) (K : Ways A) : Prop where
  spec : A.spec = W.spec
  mem : ∀ {r}, A.Mem r → W.Mem r
  ext : ∀ i, i < A.ext.size → ProcSpec A.spec V A.rels A.G A.Base A.ext[i]!
  lists : F.listsOk = true
  start : A.startOk F.firsts = true
  gate : ∃ h, A.gateOk h F.firsts = true
  plays : ∃ h, F.half A h K.plays poised st8 = true
  moves : ∃ h, F.half A h K.moves poised (stSmart 0) = true
  sizes : ∃ h, F.half A h K.sizes poised (stSmart 1) = true
  lies : ∃ h, (Ways.lain.all fun d => F.half A h K.lies waiting (stLull d)) = true

namespace Checks
theorem out (C : Checks F K) : ∀ a ∈ F.cells, a < 0x800 ∧ inRanges moveRanges a = false ∧ a ≠ 9 ∧ a ≠ 0x747 := by
  have l := C.lists
  simp only [Frame.listsOk, Bool.and_eq_true] at l
  intro a ha; simpa [and_assoc] using List.all_eq_true.1 l.2 a ha

variable (C : Checks F K)
include C
theorem same_step (h : Play.Stepped x y) : D.Same x y := F.same_of fun a ha => h.same a (C.out a ha).1 (C.out a ha).2.1
theorem same_size (h : Sizing x y) : D.Same x y := F.same_of fun a ha => h.same a (C.out a ha).1 (C.out a ha).2.1
theorem same_tick (h : Tocked x y) : D.Same x y := F.same_of fun a ha => h.2.2.2 a (C.out a ha).2.2.2 (C.out a ha).2.2.1
theorem same_inc (h : Counted x y) : D.Same x y := F.same_of fun a ha => h.2 a (C.out a ha).2.2.1

theorem three_same {J1 J2 : Joint A} (h1 : ∀ x y, J1.eff x y → D.Same x y) (h2 : ∀ x y, J2.eff x y → D.Same x y) :
    ∀ j ∈ ([(.must, pauseJoint A K.lim, poised), (.gate, J1, poised), (.each, J2, Void.way)] : List (Station A)), ∀ x y, j.2.1.eff x y → D.Same x y := by
  intro j hj x y ef
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact F.same_eq ef
  · exact h1 _ _ ef
  · exact h2 _ _ ef
theorem lies_same : ∀ j ∈ K.lies, ∀ x y, j.2.1.eff x y → D.Same x y := by
  intro j hj x y ef
  simp only [Ways.lies, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact F.same_eq ef
  · exact C.same_tick ef
end Checks

/-- **Whatever he does, a tick keeps the drawn cells.** `more`: the loader is not at its last call. `Q`: the quiet cells. `up`: his height behind his routine. -/
theorem next (C : Checks F K) (he : Entry A.Between c) (more : ¬ D.AtEnd c.p.ram) (Q : Known F.quiet c.p.ram) (mode : Mode c.p.ram) (up : Readied c.p.ram) (at_ : K.Banded c.p.ram) :
    ∀ k c', Tick W.spec c k c' → k = 1 ∧ D.Keeps c.p.ram c'.p.ram ∧ W.Mem c'.p.ram := by
  have l := C.lists
  simp only [Frame.listsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at l
  obtain ⟨⟨⟨w8, w0, w1⟩, wl⟩, _⟩ := l
  have also {st : Cells} (h : Known st c.p.ram) : Known (st ++ F.quiet) c.p.ram := fun d hd => (List.mem_append.1 hd).elim (h d) (Q d)
  rcases mode with ⟨e8, z7, z⟩ | a
  · refine F.tick ⟨K.lim, C.gate, C.plays, w8, C.ext⟩ C.start C.spec C.mem he (also fun d hd => ?_) (plays_needs (awaits_promised (up.1 z)) (at_.plays e8 z))
      (C.three_same (fun _ _ => C.same_inc) fun _ _ => C.same_step) more
    simp only [st8, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [VS.mem, e8, z7, z]
  · have seven := (c.p.ram 0x747).toNat_lt
    have lying (d) (hd : d ∈ Ways.lain) (e : d.1 = 0xA) (h : Play.within d.2.1 d.2.2 (c.p.ram 0x747) = true) : ∀ k c', Tick W.spec c k c' → k = 1 ∧ D.Keeps c.p.ram c'.p.ram ∧ W.Mem c'.p.ram := by
      obtain ⟨g, hg⟩ := C.lies
      refine F.tick ⟨K.lim, C.gate, ⟨g, List.all_eq_true.1 hg d hd⟩, List.all_eq_true.1 wl d hd, C.ext⟩ C.start C.spec C.mem he (also fun x hx => ?_) lies_needs C.lies_same more
      simp only [stLull, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [VS.mem, a.task, e]
      · exact mem_bytes.2 h
    by_cases top : 0xF1 ≤ (c.p.ram 0x747).toNat
    · exact lying (0xA, 0xF1, 0xFF) (by decide) rfl (within_iff.2 ⟨top, by show _ ≤ 255; omega⟩)
    by_cases low : (c.p.ram 0x747).toNat = 0xC9
    · exact lying (0xA, 0xC9, 0xC9) (by decide) rfl (within_iff.2 ⟨by show 201 ≤ _; omega, by show _ ≤ 201; omega⟩)
    have rng : Play.within 0xCA 0xF0 (c.p.ram 0x747) = true := within_iff.2 ⟨by have := a.count; show 202 ≤ _; omega, by show _ ≤ 240; omega⟩
    have st (z : UInt8) (e : c.p.ram 0x70B = z) : Known (stSmart z) c.p.ram := fun d hd => by
      simp only [stSmart, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [VS.mem, a.task]
      · exact mem_bytes.2 rng
      · simp [VS.mem, e]
    rcases a.size with z | z
    · exact F.tick ⟨K.lim, C.gate, C.moves, w0, C.ext⟩ C.start C.spec C.mem he (also (st 0 z)) (hurt_needs (fun _ => trivial) (up.1 z) (at_.moves a.task z))
        (C.three_same (fun _ _ => C.same_tick) fun _ _ => C.same_step) more
    · exact F.tick ⟨K.lim, C.gate, C.sizes, w1, C.ext⟩ C.start C.spec C.mem he (also (st 1 z)) (hurt_needs (fun _ => trivial) (up.2 z) (at_.sizes a.task z))
        (C.three_same (fun _ _ => C.same_tick) fun _ _ => C.same_size) more

#print axioms next
end Smb.Level.Play.Drawing
