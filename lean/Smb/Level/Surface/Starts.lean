import Smb.Level.Surface.Through
import Smb.Level.Pipe.Starts

/-!
# A start of play in 1-1 begins the surface leg

`Restart.surface`: control at the start of the level, from the menu, after a death or after a game over. It needs the cells of `openers`: the timer shows 400, and the first entry of the enemy data, which is the pointer to the bonus
room, is behind the loader.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
open Smb.Bound.Opening33 (X)

/-- `A`'s condition with the cells `fix` is `B`'s. -/
def Area.narrowsTo (A B : Area) (fix : List (UInt16 × UInt8)) : Bool :=
  A.world == B.world && A.level == B.level && decide (B.G.size ≤ 0x800) &&
    (List.range 0x800).all (fun n =>
      match fix.lookup n.toUInt16 with
      | some v => (gAt B.G n.toUInt16).mem v
      | none => (gAt A.G n.toUInt16).sub (gAt B.G n.toUInt16)) &&
    (List.range B.rels.size).all fun n => (List.range A.rels.size).any fun m => tieSub A.rels[m]! B.rels[n]!

theorem Area.Mem.narrow {A B : Area} {fix : List (UInt16 × UInt8)} (h : A.narrowsTo B fix = true) {r : Ram} (m : A.Mem r)
    (f : ∀ d ∈ fix, r d.1 = d.2) : B.Mem r := by
  simp only [Area.narrowsTo, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hw, hl⟩, hs⟩, hg⟩, hr⟩ := h
  refine ⟨?_, fun a => ?_, fun n hn => ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := m.base
    exact ⟨b1, b2, hw ▸ b3, hl ▸ b4⟩
  · by_cases ha : a < 0x800
    · have k := hg a.toNat (UInt16.lt_iff_toNat_lt.1 ha)
      simp only [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at k
      split at k
      · rename_i v e
        rw [f _ (Pipe.lookup_mem e)]; exact k
      · exact VS.sub_sound k (m.glob a)
    · rw [gAt_out hs ha]; exact isTop_mem rfl _
  · obtain ⟨k, hk, ht⟩ := hr n hn
    exact relOk_widen ht (m.rel k hk)

theorem Before.imp {F G : Nat → X → Nat → Prop} {n : Nat} {r : Ram} (h : ∀ x p, F n x p → G n x p) (b : Before F n r) : Before G n r := by
  rcases b with b | b | ⟨g, b | b | ⟨b8, b⟩⟩
  · exact .inl b
  · exact .inr (.inl b)
  · exact .inr (.inr ⟨g, .inl b⟩)
  · exact .inr (.inr ⟨g, .inr (.inl b)⟩)
  · exact .inr (.inr ⟨g, .inr (.inr ⟨b8, fun v hv => h _ _ (b.run v hv), b.timer, b.size, b.star⟩)⟩)

end Smb.Level.Play

namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.Sweep (Landing Restart)
open Smb.Bound.Opening33 (X)
open Smb.Level.Pipe (blank)

/-- What a start of play needs beside `Landing` and `Restart`. -/
def openers : List (UInt16 × UInt8) := [(0x750, 0xC2), (0x751, 0), (0x760, 0), (0x759, 0), (0x787, 0x18),
  (0x7F8, 4), (0x7F9, 0), (0x7FA, 0), (0x134, 0), (0x135, 0), (0x136, 0), (0x137, 0), (0x138, 0), (0x30, 0), (0x31, 0), (0x32, 0)]

theorem blank_walk : blank.narrowsTo walk (openers.take 3) = true := by native_decide

def walkTame : Bool := (List.finRange 6).all fun k => (gAt walk.G (idOf k)).sub (tame k)
theorem walk_tame : walkTame = true := by native_decide
theorem walk_task : (gAt walk.G 0x746).sub (.set [0]) = true := by native_decide

/-- The timer shows 400. -/
theorem clocked_of {r : Ram} (m : walk.Mem r) (o : ∀ d ∈ openers, r d.1 = d.2) (e : r 0x0E = 8) : Clocked (r 0x762) 0 r := by
  have h (i : UInt16) (v : UInt8) (hi : (i, v) ∈ openers) : r i = v := o _ hi
  have t0 : r 0x746 = 0 := by simpa [VS.mem] using VS.sub_sound walk_task (m.glob 0x746)
  suffices t : Ticking 9624 0 r from ⟨t, h _ _ (by decide), rfl, t.timer, t0,
    .inl fun k => VS.sub_sound (List.all_eq_true.1 walk_tame k (List.mem_finRange k)) (m.glob _)⟩
  refine ⟨⟨⟨⟨?_, ?_, ?_⟩, fun a ha => ?_, fun a ha => ?_, by rw [e]; decide⟩, ?_⟩, t0, ?_⟩
  · rw [h 0x7F8 4 (by decide)]; decide
  · rw [h 0x7F9 0 (by decide)]; decide
  · rw [h 0x7FA 0 (by decide)]; decide
  · exact h a 0 (by revert a; decide)
  · rw [h a 0 (by revert a; decide)]; decide
  · rw [h 0x787 0x18 (by decide)]; decide
  · unfold Play.left Play.count
    rw [h 0x7F8 4 (by decide), h 0x7F9 0 (by decide), h 0x7FA 0 (by decide), h 0x787 0x18 (by decide)]; decide

theorem _root_.Smb.Level.Pipe.Going.surface {c : Plan.Core} (h : Pipe.Going blank Pace366 0 0 c ∧ c.p.ram 0x0E = 8)
    (o : ∀ d ∈ openers, c.p.ram d.1 = d.2) : Stage Fast 0 c ∧ ¬ Down c.p.ram ∧ Clocked (c.p.ram 0x762) 0 c.p.ram := by
  obtain ⟨g, e8⟩ := h
  have e := g.entry
  have m : walk.Mem c.p.ram := e.ram.mem.narrow blank_walk fun d hd => o d (List.mem_of_mem_take hd)
  refine ⟨.first ⟨{ e with ram := ⟨m, e.ram.two, e.ram.decimal⟩ }, g.aligned, g.phase.imp fun _ _ h => .inl ⟨by decide, h⟩, g.low, g.high⟩ ?_ g.lead,
    ?_, clocked_of m o e8⟩
  · rw [walk_end, ← Pipe.blank_end]; exact g.load.mono (by decide)
  · rintro (e | e) <;> rw [e8] at e <;> cases e

/-- What every start of play gives: the stage, not on the way down, and the clock. -/
def Starts (n : Nat) (F : Nat → X → Nat → Prop) (c : Plan.Core) : Prop := Stage F n c ∧ ¬ Down c.p.ram ∧ Clocked (c.p.ram 0x762) 0 c.p.ram

theorem Restart.surface {c : Plan.Core} (h : Restart c) (o : ∀ d ∈ openers, c.p.ram d.1 = d.2) : Starts 0 Fast c :=
  Pipe.Going.surface (Pipe.Restart.going h) o

#print axioms Restart.surface
end Smb.Level.Surface
