import Smb.Level.Surface.LateStep

/-!
# The movement of a live goomba

`driftJoint` at `$BF02` with one more condition: the box in front knows that the speed is 8 or `$F8`. The speed is not kept on the way there
(`MoveNormalEnemy` puts it on the stack and may write another), so the joint has to say it.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def goingC (k : Foe) : Cells := [(k.speed, .set [8, 0xF8])]

def moveJoint (k : Foe) : Joint late where
  cut := let j := (driftJoint late late_drift [k]).cut
    { j with pre := fun b => j.pre b && (known late.G b k.speed).sub (.set [8, 0xF8]) }
  eff r r' := OneMoved [k] r r' ∧ Has (goingC k) r
  need := (driftJoint late late_drift [k]).need
  sound := by
    intro b c hpc hpre f n
    simp only [Bool.and_eq_true] at hpre
    refine ((driftJoint late late_drift [k]).sound hpc hpre.1 f n).mono ?_
    rintro c' ⟨h1, h2, h3⟩
    exact ⟨h1, ⟨h2, fun d hd => by rw [List.mem_singleton.1 hd]; exact VS.sub_sound hpre.2 (known_mem f.hold _)⟩, h3⟩

def moveStations (k : Foe) : List (Station late) := [(.opt, moveJoint k, moveKept k)]

set_option maxRecDepth 100000 in
/-- A live goomba moves; then it is still alive, or gone behind the left edge. -/
theorem move_ok : ([0, 1] : List Foe).all (fun k =>
    late.tripOk (turnR [k.val]) (some (0xAF08, [turnBox 0xAF08 0xF9 k (offC k), turnBox 0xAF08 0xF9 k (liveC k)])) none (moveKept k) (cuts2 (moveStations k))
      [turnBox 0xC8FA 0xF7 k (backC ++ liveC k)] []) = true := by native_decide

theorem ends_plain : ([0, 1] : List Foe).all (fun k => plain (offC k ++ turnC k) && plain (liveC k ++ turnC k)) = true := by native_decide

/-- **From `$C8FA` with a live goomba to the end of its turn.** -/
theorem move_run {k : Foe} (hk : k ∈ ([0, 1] : List Foe)) {n : Nat} (hn : n ≤ 5000) {c : Plan.Core} (h : Here 0xC8FA 0xF7 (.set [k.x]) c)
    (b : Has backC c.p.ram) (t : Has (turnC k) c.p.ram) (l : Has (liveC k) c.p.ram) (p : Strolled n c.p.ram k) :
    Thru late.spec V c fun c' => Here 0xAF08 0xF9 (.set [k.x]) c' ∧ Has (turnC k) c'.p.ram ∧ Walker (n + 1) c'.p.ram k ∧
      (∀ a ∈ looks ++ wholeOf (1 - k), c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a := by
  refine (Area.trip late_limits (Area.routine late_loader) (moveStations k) _ _ _ _ (List.all_eq_true.1 move_ok k hk) (.inl ⟨List.mem_singleton.2 rfl, rfl⟩)
    (h.fit ((b.app l).app t).sort) (Needs2.trivial (fun j hj r => by rw [List.mem_singleton.1 hj]; exact True.intro) _)).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t => exact (t.not_whole (by simp [effs2, moveStations])).elim
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    have place : Strolled (n + 1) c'.p.ram k ∧ ∀ a ∈ looks ++ wholeOf (1 - k), c'.p.ram a = c.p.ram a := by
      have plc {r r' : Ram} (s : (moveKept k).Still r r') : ∀ a ∈ placeOf k, r' a = r a := fun a ha => s.1 a (List.mem_append_right _ ha)
      have oth {r r' : Ram} (s : (moveKept k).Still r r') : ∀ a ∈ looks ++ wholeOf (1 - k), r' a = r a := fun a ha => s.1 a (List.mem_append_left _ ha)
      rcases t with ⟨_, _, s⟩ | ⟨e, _⟩ | ⟨a, b, s1, ⟨⟨k', hk', d⟩, v⟩, _, s2⟩
      · refine ⟨?_, oth s⟩
        have q := p.same (plc s)
        exact ⟨by have := q.low; omega, by have := q.high; omega⟩
      · cases e
      · obtain rfl := List.mem_singleton.1 hk'
        have v : a k'.speed = 8 ∨ a k'.speed = 0xF8 := by simpa [VS.mem] using v (k'.speed, .set [8, 0xF8]) (by simp [goingC])
        refine ⟨((p.same (plc s1)).drift hn d v).same (plc s2), fun i hi => (oth s2 i hi).trans (Eq.trans ?_ (oth s1 i hi))⟩
        have := List.all_eq_true.1 (List.all_eq_true.1 (by native_decide : ([0, 1] : List Foe).all (fun k => (looks ++ wholeOf (1 - k)).all fun a =>
          decide (a < 0x800) && !inRanges (driftRanges k) a) = true) k' hk) i hi
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
        exact d.same i this.1 this.2
    obtain ⟨y, hy, f⟩ := box
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · obtain ⟨h1, h2⟩ := Here.of_fit f
      have h2 : Has (offC k ++ turnC k) c'.p.ram := h2.unsort (Bool.and_eq_true_iff.1 (List.all_eq_true.1 ends_plain k hk)).1
      exact ⟨h1, h2.right, .off h2.left, place.2, same⟩
    · obtain ⟨h1, h2⟩ := Here.of_fit f
      have h2 : Has (liveC k ++ turnC k) c'.p.ram := h2.unsort (Bool.and_eq_true_iff.1 (List.all_eq_true.1 ends_plain k hk)).2
      exact ⟨h1, h2.right, .live h2.left place.1, place.2, same⟩

#print axioms move_run

end Smb.Level.Surface
