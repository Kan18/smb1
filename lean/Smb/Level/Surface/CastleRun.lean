import Smb.Level.Surface.CastleWayFrame
import Smb.Level.Surface.CastleSlide

/-!
# From a low grab to the foot of the pole, counted

`Onto mds q`: what is asked behind the frame of a low grab. `OnWay mds q i`: he holds the pole, and the abstract walk (`Castle`) is `i` frames in. `Onto.next`: a
frame from there leaves his cells as they were, with the same `i` (a pause), or it is frame `i + 1`, on the pole or off it at pixel `$C6B` (`Off`).
`$746` is 0 all the time. `short`: as long as `Castle` says `i ≤ 125`, he is short of pixel 3267.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Map (Known)
open Smb.Exec.Launch Stride

/-- **Behind the frame of a low grab.** `mds`: what `$45` may be; `q`: the last place, in 1/256 pixel. -/
structure Onto (mds : List UInt8) (q : Nat) (r : Ram) : Prop where
  pole : OnPole r
  /-- His feet are at the block below the pole. -/
  low : 0xA0 ≤ r 0xCE
  place : r 0x86 = 0x59
  wait : r 0x789 = 0x18
  run : r 0x783 ≤ 0x18
  dir : r 0x45 ∈ mds
  gain : pace r ≤ q

/-- On the pole, `i` frames in. -/
structure OnWay (mds : List UInt8) (q i : Nat) (r : Ram) : Prop where
  pole : OnPole r
  low : 0xA0 ≤ r 0xCE
  walk : Castle false 3 mds 77 q i (stroller 0 r)

/-- Off the pole on the block below it, `i` frames in; the next three movements are on the ground. -/
structure Off (mds : List UInt8) (q i : Nat) (r : Ram) : Prop where
  scene : Scene r
  auto : Known [(0x0E, .set [5]), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] r
  spot : r 0x6D = 0x0C ∧ r 0x86 = 0x6B ∧ r 0x1D = 0 ∧ r 0xCE = 0xA0
  walk : Castle false 3 mds 77 q i (stroller 3 r)

section
attribute [local irreducible] last poleMap way loaderCells

theorem Onto.start {mds : List UInt8} {q : Nat} {r : Ram} (h : Onto mds q r) : OnWay mds q 0 r := by
  refine ⟨h.pole, h.low, .inl ?_⟩
  obtain ⟨_, sc, _, z, _, p, hp, k⟩ := h.pole.grip
  have one {a : UInt16} {v : UInt8} (h : (a, VS.set [v]) ∈ gripCells sc z p.1 p.2.1 [p.2.2]) : r a = v := by simpa [VS.mem] using k _ h
  have x : p.1 = 0x59 := (one (a := 0x86) (by simp [gripCells])).symm.trans h.place
  have f := ((grips_onward p hp).2.1 x).1
  have side : (stroller 0 r).side = 0x18 := h.wait
  refine ⟨one (a := 0x1D) (by simp [gripCells]), one (a := 0x57) (by simp [gripCells]), one (a := 0x705) (by simp [gripCells]), h.dir, by rw [side]; decide, .inl ⟨?_, by rw [side]; exact h.run, by rw [side]; decide, h.gain⟩⟩
  exact (one (a := 0x33) (by simp [gripCells])).trans f

/-- A pause does not count. -/
theorem OnWay.same {mds : List UInt8} {q i : Nat} {r e : Ram} (h : OnWay mds q i r) (k : ∀ a ∈ gripCellsAt, e a = r a) (s : Scene e) (g : Grip e)
    (a : Known [(0x0E, .set [5]), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] e) : OnWay mds q i e :=
  ⟨⟨g, s, a⟩, by rw [k 0xCE (by decide)]; exact h.low, by rw [stroller_same k]; exact h.walk⟩

theorem OnWay.next {mds : List UInt8} {goal q i : Nat} (v : castleOk false 3 mds goal 77 = true) (hi : i < 125) {c : Plan.Core}
    (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (h : OnWay mds q i c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ r 0x0E = 5 ∧ r 0x746 = 0 ∧ r 0x747 = 0 ∧
      (((∀ a ∈ gripCellsAt, r a = c.p.ram a) ∧ OnWay mds q i r) ∨ OnWay mds q (i + 1) r ∨ Off mds q (i + 1) r)) c' := by
  have x := way_run (push := false) (ground := 3) (sure := 0) he coins h.pole
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  obtain ⟨b, k, s, a, w⟩ := e.ram
  have a5 {x : UInt16} {v : UInt8} (m : (x, VS.set [v]) ∈ ([(0x0E, .set [5]), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] : Cells)) : c'.p.ram x = v := by
    simpa [VS.mem] using a _ m
  refine ⟨n1, { e with ram := ⟨b, a5 (by simp), a5 (by simp), a5 (by simp), ?_⟩ }⟩
  have lo := k.low h.low
  by_cases still : ∀ a ∈ gripCellsAt, c'.p.ram a = c.p.ram a
  · refine .inl ⟨still, h.same still s ?_ a⟩
    exact h.pole.grip.move (fun i hi _ _ => still i hi) (by rw [still _ (by decide)]; exact h.pole.grip.1) s.map
  · rcases w with ⟨w, p⟩ | ⟨w, d⟩
    · exact .inr (.inl ⟨p, lo.1, h.walk.move v hi w⟩)
    · have f := lo.2 d
      exact .inr (.inr ⟨s, a, ⟨d.spot.1, d.spot.2, f.1, f.2⟩, h.walk.move v hi w⟩)

/-- He is short of the castle's door. -/
theorem OnWay.short {mds : List UInt8} {goal q i : Nat} (v : castleOk false 3 mds goal 77 = true) (hi : i ≤ 125) (room : q + 18 * 256 + goal < 3267 * 256)
    {r : Ram} (h : OnWay mds q i r) : pace r < 3267 * 256 := by
  have : pace r ≤ _ := h.walk.near v hi
  omega
theorem Off.short {mds : List UInt8} {goal q i : Nat} (v : castleOk false 3 mds goal 77 = true) (hi : i ≤ 125) (room : q + 18 * 256 + goal < 3267 * 256)
    {r : Ram} (h : Off mds q i r) : pace r < 3267 * 256 := by
  have : pace r ≤ _ := h.walk.near v hi
  omega
/-- He comes off the pole no sooner than 48 frames in. -/
theorem Off.late {mds : List UInt8} {q i : Nat} {r : Ram} (h : Off mds q i r) : 48 ≤ i := by
  rcases h.walk with w | ⟨_, _, n, w, _⟩
  · have e : r 0x1D = 3 := w.1
    rw [h.spot.2.2.1] at e; exact absurd e (by decide)
  · omega
end

#print axioms OnWay.next
#print axioms Onto.start
end Smb.Level.Surface.Home
