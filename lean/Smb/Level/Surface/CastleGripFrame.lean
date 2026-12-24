import Smb.Level.Surface.CastleGrip
import Smb.Level.Surface.CastleHang

/-!
# A frame on the pole with `$0E = 5`

`grip_step`: what the two halves of such a frame come to: he is left alone (`$8178` behind the pause test, or a paused game), or the timers `$783` and `$789`
go down and his routine makes the step of the tables. `grip_stroll`: that step is one of `Stroll`, so `Castle` counts it.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room

/-- One frame on the pole, from `r` to `e`; `a` and `b` are the states around his routine. -/
def Gripped (r e : Ram) : Prop := (∀ i ∈ gripCellsAt, e i = r i) ∨
  ∃ a b, (∀ i ∈ gripCellsAt, i ≠ 0x783 → i ≠ 0x789 → a i = r i) ∧ a 0x783 = lower (r 0x783) ∧ a 0x789 = lower (r 0x789) ∧ HoldStep a b ∧
    ∀ i ∈ gripCellsAt, e i = b i

theorem lower_le {u v : UInt8} (h : u ≤ v) : lower u ≤ v := by
  unfold lower
  split
  · rename_i n
    have n : u ≠ 0 := by simpa using n
    bv_decide
  · exact UInt8.zero_le

private theorem grip_clock : ∀ i ∈ gripCellsAt, i ≠ 0x783 → i ≠ 0x789 → i < 0x800 ∧ inRanges clockRanges i = false := by decide
private theorem map_clock : ∀ d ∈ poleMap, d.1 < 0x800 ∧ inRanges clockRanges d.1 = false := by
  have : (poleMap.all fun d => decide (d.1 < 0x800) && !inRanges clockRanges d.1) = true := by native_decide
  intro d hd; simpa using List.all_eq_true.1 this d hd
/-- The cells of `Grip`, besides the map. -/
private theorem grip_cells : ∀ sc ∈ screens, ∀ z ∈ sizes, ∀ p ∈ grips, ∀ d ∈ gripCells sc z p.1 p.2.1 [p.2.2],
    d ∈ poleMap ∨ (d.1 ∈ gripCellsAt ∧ d.1 ≠ 0x783 ∧ d.1 ≠ 0x789) := by
  intro sc hs z _ p _ d hd
  rcases List.mem_append.1 hd with hd | hd
  · refine .inr ?_
    rcases List.mem_append.1 hd with hd | hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
    · simp only [screens, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> (dsimp only; decide))
  · exact .inl hd

/-- The pole and what is around it, in the block buffer. -/
def MapAt (r : Ram) : Prop := ∀ d ∈ poleMap, d.2.mem (r d.1) = true
theorem Grip.map {r : Ram} (g : Grip r) : MapAt r := by
  obtain ⟨_, sc, _, z, _, p, _, k⟩ := g
  exact fun d hd => k d (List.mem_append_right _ hd)

/-- `Grip` lives in the followed cells and the map. -/
theorem Grip.move {r a : Ram} (g : Grip r) (h : ∀ i ∈ gripCellsAt, i ≠ 0x783 → i ≠ 0x789 → a i = r i) (t : a 0x789 ≤ 0x18)
    (map : MapAt a) : Grip a := by
  obtain ⟨_, sc, hs, z, hz, p, hp, k⟩ := g
  refine ⟨t, sc, hs, z, hz, p, hp, fun d hd => ?_⟩
  rcases grip_cells sc hs z hz p hp d hd with m | ⟨c, n1, n2⟩
  · exact map d m
  · rw [h _ c n1 n2]; exact k d hd

section
attribute [local irreducible] last poleMap

/-- What the timers leave at his routine. -/
theorem down_of {r p d a : Ram} (s1 : gripHead.Still r p) (down : PoleDown p d) (s2 : gripHead.Still d a) :
    (∀ i ∈ gripCellsAt, i ≠ 0x783 → i ≠ 0x789 → a i = r i) ∧ a 0x783 = lower (r 0x783) ∧ a 0x789 = lower (r 0x789) ∧ ∀ d ∈ poleMap, a d.1 = r d.1 := by
  have at1 {i} (h : i ∈ gripCellsAt) : i ∈ gripHead.held := List.mem_append_left _ h
  have at2 {d : UInt16 × VS} (h : d ∈ poleMap) : d.1 ∈ gripHead.held := List.mem_append_right _ (List.mem_map.2 ⟨d, h, rfl⟩)
  refine ⟨fun i hi n1 n2 => ?_, ?_, ?_, fun x hx => ?_⟩
  · have := grip_clock i hi n1 n2
    exact (s2.1 i (at1 hi)).trans ((down.same i this.1 this.2).trans (s1.1 i (at1 hi)))
  · rw [s2.1 _ (at1 (by decide)), down.t783, s1.1 _ (at1 (by decide))]
  · rw [s2.1 _ (at1 (by decide)), down.t789, s1.1 _ (at1 (by decide))]
  · have := map_clock x hx
    exact (s2.1 _ (at2 hx)).trans ((down.same _ this.1 this.2).trans (s1.1 _ (at2 hx)))

theorem grip_needs {r : Ram} (g : Grip r) : Needs2 gripHead gripStations r := by
  refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
  have e : b = a := e
  subst e
  refine ⟨fun e => (by cases e), fun p s' => ⟨trivial, fun d down => ?_⟩⟩
  refine ⟨fun e => (by cases e), fun q s'' => ⟨?_, fun _ _ => trivial⟩⟩
  obtain ⟨k, _, t, m⟩ := down_of (s.trans s') down s''
  exact g.move k (by rw [t]; exact lower_le g.1) fun d hd => by rw [m d hd]; exact g.map d hd

theorem grip_step {r e : Ram} {J : Joint last} (hJ : ∀ {x y : Ram}, J.eff x y → ∀ i ∈ gripCellsAt, y i = x i)
    (h : Halves lastGrip gripHead (effs2 gripStations) gripTail (effs2 [(.must, J, gripTail)]) r e) : Gripped r e := by
  have at1 {i} (h : i ∈ gripCellsAt) : i ∈ gripHead.held := List.mem_append_left _ h
  rcases h with t | ⟨s, kn, t, t'⟩
  · rcases t with t | t | ⟨a, b, s, k, t⟩
    · cases t.1
    · cases t.1
    have k : b = a := k
    subst k
    rcases t with t | t | ⟨p, d, s', down, t⟩
    · cases t.1
    · have q := s.trans t.2.2
      exact .inl fun i hi => q.1 i (at1 hi)
    rcases t with t | t | ⟨x, y, s'', w, t⟩
    · cases t.1
    · cases t.1
    · cases t.1
  · rcases t with t | t | ⟨a, b, s1, k, t⟩
    · cases t.1
    · cases t.1
    have k : b = a := k
    subst k
    rcases t with t | t | ⟨p, d, s2, down, t⟩
    · cases t.1
    · cases t.2.1
    rcases t with t | t | ⟨x, y, s3, w, t⟩
    · cases t.1
    · cases t.1
    have w : HoldStep x y := w
    have down : PoleDown p d := down
    have s4 : gripHead.Still y s := t.2
    obtain ⟨k1, k2, k3, _⟩ := down_of (s1.trans s2) down s3
    have tail : ∀ i ∈ gripCellsAt, e i = s i := by
      rcases t' with t | t | ⟨u, v, u1, j, t⟩
      · cases t.1
      · cases t.1
      · have t : gripTail.Still v e := t.2
        exact fun i hi => (t.1 i hi).trans ((hJ j i hi).trans (u1.1 i hi))
    exact .inr ⟨x, y, k1, k2, k3, w, fun i hi => (tail i hi).trans (s4.1 i (at1 hi))⟩

/-- **A frame on the pole with `$0E = 5`.** It asks that `$30` to `$32` hold no hammer (`slotCells`). -/
theorem grip_frame {w : List UInt16} {hk : last.loadKeeps gripCellsAt = true}
    (kinds : last.Kinds w stGrip (0xAEF6, lastGrip) gripHead gripStations gripTail [(.must, gripLoadJ hk, gripTail)])
    {c : Plan.Core} (he : Entry last.Between c) (h : Fit stGrip c.p.ram) (g : Grip c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ Gripped c.p.ram r ∧ Fit [(0x0E, .set [5]), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] r) c' := by
  have x := kinds.route he h (grip_needs g) fun s _ _ _ => Needs2.trivial (fun j hj r => by
      rw [List.mem_singleton.1 hj]; exact True.intro) _
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  have k := grip_step (J := gripLoadJ hk) (fun h => h.2) e.ram.2
  refine ⟨n1, { e with ram := ⟨e.ram.1, k, fun d hd => ?_⟩ }⟩
  have keep (a : UInt16) (ha : a = 0x0E ∨ a = 0x746 ∨ a = 0x747 ∨ a = 0x70B) : c'.p.ram a = c.p.ram a := by
    have c1 : a ∈ gripCellsAt ∧ a ≠ 0x783 ∧ a ≠ 0x789 ∧ a < 0x800 ∧ inRanges holdRanges a = false := by rcases ha with rfl | rfl | rfl | rfl <;> decide
    rcases k with k | ⟨x, y, k1, _, _, w, k2⟩
    · exact k a c1.1
    · exact (k2 a c1.1).trans ((w.same a c1.2.2.2.1 c1.2.2.2.2).trans (k1 a c1.1 c1.2.1 c1.2.2.1))
  have f (hd : d ∈ stGrip) := h d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · simpa only [keep _ (.inl rfl)] using f (by simp [stGrip])
  · simpa only [keep _ (.inr (.inr (.inr rfl)))] using f (by simp [stGrip])
  · simpa only [keep _ (.inr (.inl rfl))] using f (by simp [stGrip])
  · simpa only [keep _ (.inr (.inr (.inl rfl)))] using f (by simp [stGrip])
end

#print axioms grip_frame
end Smb.Level.Surface.Home
