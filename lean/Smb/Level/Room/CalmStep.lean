import Smb.Level.Room.CalmWalk
import Smb.Level.Room.WalkPlace

/-!
# His part of a frame as a joint for `calm`

`walkJoint t`: the cut `walkCut`, `$B0E9` to `$B15D`, with `moved_collided` in `tidy` behind it. `t` is his state at the start of the frame.
That `calm` holds again is the walk theorem's doing, not the solver's: no brick is bumped, so the seven cells stay 0.
-/
namespace Smb.Level.Room
open Smb Smb.Plan Smb.Goal Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Model.Game Smb.Movement
open Smb.Bound.LaunchMotion Smb.Bound.SurfaceTiming Smb.Bound.RoomPaths
open Smb.Model.Game.BonusCoinLink (tR bufMapOf)
open Smb.Goal.BonusFaithDP (RoomBuf)

/-- What the walk needs when the frame gets to `$B0E9`, besides `calm`. -/
structure WalkNeed (t : T) (r : Ram) : Prop where
  small : Small r
  enabled : r 0x70B = 0
  speed : r 0x9F + 0x40 < 0x80
  room : RoomBuf (bufMapOf r)
  timed : tR r = terrainTimers t
  place : InPlace (bufMapOf r) (input r) t

private theorem calm_park : ([(0x723, .set [1]), (0x71A, .set [0]), (0x71C, .set [0]), (0x71B, .set [0]), (0x71D, .set [0xFF]), (0x704, .set [0]),
    (0x70E, .set [0]), (0x1D, .set [0, 1, 2]), (0x74E, .set [2])] : Cells).all (fun d => (gAt calm.G d.1).sub d.2) = true := by native_decide

theorem calm_controls {t : T} {r : Ram} (m : calm.Mem r) (eng : r 0x0E = 8) (n : WalkNeed t r) : Controls r := by
  have k {d : UInt16 × VS} (h : d ∈ ([(0x723, .set [1]), (0x71A, .set [0]), (0x71C, .set [0]), (0x71B, .set [0]), (0x71D, .set [0xFF]), (0x704, .set [0]),
    (0x70E, .set [0]), (0x1D, .set [0, 1, 2]), (0x74E, .set [2])] : Cells)) : d.2.mem (r d.1) = true :=
    VS.sub_sound (List.all_eq_true.1 calm_park d h) (m.glob d.1)
  have one {a : UInt16} {v : UInt8} (h : (VS.set [v]).mem (r a) = true) : r a = v := by simpa [VS.mem] using h
  have park : Parked r := ⟨one (k (d := (0x723, .set [1])) (by simp)), one (k (d := (0x71A, .set [0])) (by simp)), one (k (d := (0x71C, .set [0])) (by simp)),
    one (k (d := (0x71B, .set [0])) (by simp)), one (k (d := (0x71D, .set [0xFF])) (by simp)),
    by rw [one (k (d := (0x74E, .set [2])) (by simp))]; decide, one (k (d := (0x704, .set [0])) (by simp)), one (k (d := (0x70E, .set [0])) (by simp))⟩
  have st := k (d := (0x1D, .set [0, 1, 2])) (by simp)
  simp only [VS.mem, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at st
  exact controls_of park eng n.enabled st n.speed n.timed n.place

/-- What it does. -/
structure Walk (t : T) (r r' : Ram) : Prop where
  walked : Walked r (input r) t r'
  same : ∀ a, a < 0x800 → inRanges (moveRanges ++ hitRanges) a = false → r' a = r a

theorem ranges_append (l m : List (UInt16 × UInt16)) (a : UInt16) : inRanges (l ++ m) a = (inRanges l a || inRanges m a) := by
  simp only [inRanges, List.any_append]

private theorem zero_kept : calmCells.all (fun d => decide (d.1 < 0x800) && !inRanges moveRanges d.1 &&
    (Call.callerCells.contains d.1 || !inRanges hitRanges d.1)) = true := by native_decide

theorem Walk.zero {t : T} {r r' : Ram} (w : Walk t r r') (z : ∀ d ∈ calmCells, r d.1 = 0) : ∀ d ∈ calmCells, r' d.1 = 0 := by
  intro d hd
  have k := List.all_eq_true.1 zero_kept d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, List.contains_eq_mem] at k
  obtain ⟨⟨lt, mv⟩, k | k⟩ := k
  · exact (w.walked.kept _ k lt mv).trans (z d hd)
  · exact (w.same _ lt (by rw [ranges_append, mv, k]; rfl)).trans (z d hd)

section
attribute [local irreducible] calm tidy
def walkJoint (t : T) : Joint calm where
  cut := walkCut calm.G
  eff := Walk t
  need := WalkNeed t
  sound := by
    intro x c hpc hpre f n
    have hh := f.hold
    simp only [walkCut, Bool.and_eq_true, beq_iff_eq] at hpre
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hpre
    have one {a : UInt16} {v : UInt8} (h : (known calm.G x a).sub (.set [v]) = true) : c.p.ram a = v := by
      simpa [VS.mem] using VS.sub_sound h (known_mem hh a)
    have fr : FrameOk 0xF7 c.p.ram := fun e he => one (List.all_eq_true.1 h6 e he)
    have w := moved_collided tidy_limits tidy_move tidy_collide (c := c) ⟨hh.pc.trans hpc, f.code, hh.bad, hh.i, f.ctrl, hh.sp.trans h1⟩
      (mem_flags _ (VS.sub_sound h2 hh.p)) (one h4) fr (calm_tidy f.mem) (calm_controls f.mem (one h4) n) n.small (one h5) n.room n.timed n.place.toFree
    rw [tidy_spec, ← calm_spec] at w
    refine w.mono ?_
    rintro d ⟨at_, fl, m, same, wk⟩
    have same (a : UInt16) (lt : a < 0x800) (h : inRanges (moveRanges ++ hitRanges) a = false) : d.p.ram a = c.p.ram a := by
      rw [ranges_append, Bool.or_eq_false_iff] at h; exact same a lt h.1 h.2
    have e : Walk t c.p.ram d.p.ram := ⟨wk, same⟩
    have mem : calm.Mem d.p.ram := calm_of m (e.zero (calm_zero f.mem))
    exact ⟨⟨_, List.mem_singleton.2 rfl, past_fit f h1 h3 ⟨at_, fl, mem, same⟩ fun d' hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · simp [VS.mem, wk.engine]
        · simp [VS.mem, wk.high]⟩, e, fun a ha => same a (by revert a; decide) (by revert a; decide)⟩
end

#print axioms walkJoint
end Smb.Level.Room
