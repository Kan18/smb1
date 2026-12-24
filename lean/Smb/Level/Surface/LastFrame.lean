import Smb.Level.Surface.LastWalk
import Smb.Level.Surface.LastRoamHead
import Smb.Level.Surface.LastRoamTail
import Smb.Level.Play.Sinks
import Smb.Level.Play.EndingStep

/-!
# A frame at the end of the level

`roam_frame`: from `$0E` not 3, 5 or 6 a frame ends in play, and if `$0E` has become 3 the count `$6DE` is `$30` and `$1D` at most 2.
`walk_frame`: from `$0E = 5`, with the star flag's task at most 4, a frame ends in play with `$0E` at 5 or 6, and `$759` stays.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- Where he goes down a pipe, the count is new and he stands, jumps or falls. -/
def Sunken (r : Ram) : Prop := r 0x0E = 3 → r 0x6DE = 0x30 ∧ (r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2)

theorem roam_kinds : last.Kinds lastCells stRoam (0xAEF6, lastRoam) roam roamHead roamTail roamEnd where
  start := last_start
  gate := ⟨_, last_gate⟩
  head := ⟨_, last_roamHead⟩
  tail := ⟨_, last_roamTail⟩
  within := by native_decide
  ext := Area.routine last_loader
  low := last_low

theorem walk_kinds : last.Kinds lastCells stWalk (0xAEF6, lastWalk) walk5 walkHead walk5 walkEnd where
  start := last_start
  gate := ⟨_, last_gate⟩
  head := ⟨_, last_walkHead⟩
  tail := ⟨_, last_walkTail⟩
  within := by native_decide
  ext := Area.routine last_loader
  low := last_low

/-- A half that ends at `$8178` before the enemies ends at the pause test. -/
theorem halted {m : Follow} {R : Ram → Ram → Prop} {es : List (Play.Kind × (Ram → Ram → Prop) × Follow)} {r r' : Ram}
    (t : Trip true false m ((.must, fun r r' => r' = r, m) :: (.gate, R, m) :: es) r r') (h : ∀ s ∈ es, s.1 ≠ .gate) : m.Still r r' := by
  obtain ⟨a0, a, h1, h2, t⟩ := Trip.must t
  have h2 : a = a0 := h2
  subst h2
  rcases t.gate with t | ⟨_, _, _, _, t⟩
  · exact h1.trans t
  · exact (t.not_whole h).elim

theorem last_loadEff {x y : Ram} (h : lastLoadJ.eff x y) {a : UInt16} (ha : a ∈ lastCells) : y a = x a := h.2 a ha

theorem roam_frame {c : Plan.Core} (he : Entry last.Between c) (h : Fit stRoam c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ Sunken r) c' := by
  have x := roam_kinds.route he h (Needs2.trivial (fun j hj r => by
      simp only [roamHead, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact True.intro) _) fun s _ _ _ => Needs2.trivial (fun j hj r => by
      simp only [roamEnd, List.mem_singleton] at hj
      subst hj; exact True.intro) _
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  refine ⟨n1, { e with ram := ⟨e.ram.1, ?_⟩ }⟩
  have no {x : Ram} (h : (VS.set [4, 5, 6, 8, 9, 0xA, 0xB, 0xC]).mem (x 0x0E) = true) : Sunken x := fun k => by rw [k] at h; cases h
  rcases e.ram.2 with t | ⟨s, kn, _, t⟩
  · have st := halted (es := effs2 (roamHead.drop 2)) t (by decide)
    rcases st.2 _ (List.mem_singleton.2 rfl) with k | k
    · have := h (0x0E, .set [4, 8, 9, 0xA, 0xB, 0xC]) (by simp [stRoam])
      intro k'
      rw [← k, k'] at this; cases this
    · exact no k
  · have q : Sunken s := by
      obtain ⟨y, hy, k⟩ := kn
      simp only [lastRoam, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact no (k (0x0E, .set [4, 5, 6, 8, 9, 0xA, 0xB, 0xC]) (by simp [midBox]))
      · exact fun _ => ⟨by simpa [VS.mem] using k (0x6DE, .set [0x30]) (by simp [midBox]), by simpa [VS.mem] using k (0x1D, .set [0, 1, 2]) (by simp [midBox])⟩
    refine Trip.inv Sunken (fun m' hm x y st q => ?_) (fun j hj x y ef q => ?_) t q
    · have hm : m' = roamTail := by simpa [roamEnd, effs2] using hm
      subst hm
      have six : y 0x6DE = x 0x6DE := st.1 _ (List.mem_singleton.2 rfl)
      rcases st.2 (0x0E, .set [4, 5, 6, 8, 9, 0xA, 0xB, 0xC]) (by simp [roamTail]) with k | k
      · intro k'
        obtain ⟨q1, q2⟩ := q (k.symm.trans k')
        refine ⟨six.trans q1, ?_⟩
        rcases st.2 (0x1D, .set [0, 1, 2]) (by simp [roamTail]) with k | k
        · have k : y 0x1D = x 0x1D := k
          rw [k]; exact q2
        · simpa [VS.mem] using k
      · exact no k
    · have hj : j = (.must, lastLoadJ.eff, roamTail) := by simpa [roamEnd, effs2] using hj
      subst hj
      have l {a : UInt16} (ha : a ∈ lastCells) : y a = x a := last_loadEff ef ha
      unfold Sunken at q ⊢
      rw [l (a := 0x0E) (by decide), l (a := 0x6DE) (by decide), l (a := 0x1D) (by decide)]; exact q

theorem walk_frame {c : Plan.Core} (he : Entry last.Between c) (h : Fit stWalk c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ Busy r ∧ r 0x759 = c.p.ram 0x759) c' := by
  have x := walk_kinds.route he h (Needs2.trivial (fun j hj r => by
      simp only [walkHead, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> exact True.intro) _) fun s _ _ _ => Needs2.trivial (fun j hj r => by
      simp only [walkEnd, List.mem_singleton] at hj
      subst hj; exact True.intro) _
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  refine ⟨n1, { e with ram := ⟨e.ram.1, ?_⟩ }⟩
  let Q (r : Ram) : Prop := Busy r ∧ r 0x759 = c.p.ram 0x759
  have still {x y : Ram} (st : walk5.Still x y) (q : Q x) : Q y := by
    refine ⟨?_, (st.1 _ (List.mem_singleton.2 rfl)).trans q.2⟩
    rcases st.2 _ (List.mem_singleton.2 rfl) with k | k
    · have k : y 0x0E = x 0x0E := k
      have := q.1
      unfold Busy at this ⊢; rw [k]; exact this
    · exact ends_mem.1 k
  have q0 : Q c.p.ram := ⟨.inl (by simpa [VS.mem] using h (0x0E, .set [5]) (by simp [stWalk])), rfl⟩
  have keep {x y : Ram} (e1 : y 0x0E = x 0x0E) (e2 : y 0x759 = x 0x759) (q : Q x) : Q y := by
    refine ⟨?_, e2.trans q.2⟩
    have := q.1
    unfold Busy at this ⊢; rw [e1]; exact this
  rcases e.ram.2 with t | ⟨s, _, t1, t2⟩
  · exact still (halted (es := effs2 (walkHead.drop 2)) t (by decide)) q0
  · have q1 : Q s := by
      refine Trip.inv Q (fun m' hm x y st q => ?_) (fun j hj x y ef q => ?_) t1 q0
      · have hm : m' = walk5 := by simpa [walkHead, effs2] using hm
        subst hm; exact still st q
      · simp only [walkHead, effs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl
        · have ef : y = x := ef
          subst ef; exact q
        · have ef : y = x := ef
          subst ef; exact q
        · obtain ⟨_, _, _, _, o⟩ : Scroll.Scrolled x y := ef
          exact keep (o _ (by decide)) (o _ (by decide)) q
    refine Trip.inv Q (fun m' hm x y st q => ?_) (fun j hj x y ef q => ?_) t2 q1
    · have hm : m' = walk5 := by simpa [walkEnd, effs2] using hm
      subst hm; exact still st q
    · have hj : j = (.must, lastLoadJ.eff, walk5) := by simpa [walkEnd, effs2] using hj
      subst hj
      exact keep (last_loadEff ef (by decide)) (last_loadEff ef (by decide)) q

#print axioms roam_frame
#print axioms walk_frame
end Smb.Level.Surface
