import Smb.Level.Room.WideTail
import Smb.Level.Room.CalmFrame

/-! # What the second half of a frame does to the state in `roomWide` -/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

/-- What the second half does. -/
structure After (r r' : Ram) : Prop where
  same : ∀ a ∈ behindCells, r' a = r a
  paid : Paid r r'

theorem After.of_still {r r' : Ram} (h : tailed.Still r r') : After r r' :=
  have k {a} (ha : a ∈ clockCells) : r' a = r a := h.1 a (List.mem_append_right _ ha)
  ⟨fun a ha => h.1 a (List.mem_append_left _ ha), .inl ⟨k (by simp [clockCells]),
    count_eq ⟨k (by simp [clockCells]), k (by simp [clockCells]), k (by simp [clockCells])⟩⟩⟩

private theorem apart : ∀ a ∈ behindCells, a < 0x800 ∧ inRanges (digitWrites 0xF7) a = false ∧ a ≠ 0x787 := by decide

theorem wide_tail_needs (r : Ram) : Needs2 tailed wideTail r := by
  refine Needs2.trivial (fun j hj r => ?_) r
  simp only [wideTail, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> trivial

theorem after_of {r r' : Ram} (t : Trip true true tailed (effs2 wideTail) r r') : After r r' := by
  -- behind the return
  have last {x y : Ram} (t : Trip true true tailed (effs2 [((.must : Play.Kind), markJointAt roomWide wide_limits 0xAF38, tailed)]) x y) :
      tailed.Still x y := by
    rcases t with t | t | ⟨a, b, s, k, t⟩
    · cases t.1
    · cases t.1
    have k : b = a := k
    subst k
    exact s.trans t.2
  -- behind the test of `$787`
  have mid {x y : Ram} (t : Trip true true tailed (effs2 [((.opt : Play.Kind), takeWide, tailed),
        (.must, markJointAt roomWide wide_limits 0xAF38, tailed)]) x y) : After x y := by
    rcases t with t | t | ⟨a, b, s, k, t⟩
    · exact .of_still (last t.2)
    · cases t.1
    obtain ⟨m, e, l⟩ : ∃ m, Reset a m ∧ Less 0xF7 m b := k
    have p := After.of_still s
    have z := After.of_still (last t)
    have cs : count a = count x ∧ a 0x787 = x 0x787 :=
      ⟨count_eq ⟨s.1 _ (by decide), s.1 _ (by decide), s.1 _ (by decide)⟩, s.1 _ (by decide)⟩
    have lt := last t
    have cz : count y = count b ∧ y 0x787 = b 0x787 :=
      ⟨count_eq ⟨lt.1 _ (by decide), lt.1 _ (by decide), lt.1 _ (by decide)⟩, lt.1 _ (by decide)⟩
    have cx : count m = count a := count_eq ⟨e.2.2 _ (by decide) (by decide), e.2.2 _ (by decide) (by decide), e.2.2 _ (by decide) (by decide)⟩
    refine ⟨fun i hi => ?_, .inr ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨h1, h2, h3⟩ := apart i hi
      exact (z.same i hi).trans ((l.same i h1 h2).trans ((e.2.2 i h1 h3).trans (p.same i hi)))
    · rw [← cs.2]; exact e.1
    · rw [cz.2]; exact (l.same _ (by decide) (by decide)).trans e.2.1
    · rw [cz.1, ← l.one, cx, cs.1]
  rcases t with t | t | ⟨a, b, s, k, t⟩
  · exact mid t.2
  · cases t.1
  have k : b = a := k
  subst k
  have q := mid t
  have p := After.of_still s
  refine ⟨fun i hi => (q.same i hi).trans (p.same i hi), ?_⟩
  have e1 : b 0x787 = r 0x787 := s.1 _ (by decide)
  have e2 : count b = count r := count_eq ⟨s.1 _ (by decide), s.1 _ (by decide), s.1 _ (by decide)⟩
  have := q.paid
  unfold Paid at this ⊢
  rwa [e1, e2] at this

end Smb.Level.Room
