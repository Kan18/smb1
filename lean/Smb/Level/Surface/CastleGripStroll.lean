import Smb.Level.Surface.CastleGripFrame

/-!
# A frame on the pole is a step of `Stroll`

`Gripped.stroll`: with `Grip` at its start, the frame `Gripped` is one of `paused`, `hangs`, `over` and `off`, and `Grip` holds again behind it, or he is off the pole
at pixel `$C6B`. `Grip` behind the frame asks for the map there (`MapAt`): that the loader leaves the pole's columns alone is not said here.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Opening33 (X readX)

theorem shot_of {sc : Cells} (hs : sc ∈ screens) {r : Ram} (h : ∀ d ∈ sc, d.2.mem (r d.1) = true) : Shot r := by
  have key : ∀ sc ∈ screens, ((0x71A, VS.set [0x0B]) ∈ sc ∧ (0x71C, rising 0xD9 39) ∈ sc) ∨ ((0x71A, VS.set [0x0C]) ∈ sc ∧ (0x71C, VS.set [0]) ∈ sc) ∨
      ((0x71A, VS.set [0x0C]) ∈ sc ∧ (0x71C, rising 1 73) ∈ sc) := by
    intro sc hs
    simp only [screens, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp
  have lo : ∀ u ∈ (List.range 39).map (fun i => (0xD9 + i).toUInt8), 0xD9 ≤ u := by decide
  have hi : ∀ u ∈ (List.range 73).map (fun i => (1 + i).toUInt8), u ≤ 0x49 := by decide
  rcases key sc hs with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨by simpa [VS.mem] using h _ a, lo _ (by simpa [rising, VS.mem] using h _ b)⟩
  · have z : r 0x71C = 0 := by simpa [VS.mem] using h _ b
    exact .inr ⟨by simpa [VS.mem] using h _ a, by rw [z]; decide⟩
  · exact .inr ⟨by simpa [VS.mem] using h _ a, hi _ (by simpa [rising, VS.mem] using h _ b)⟩

theorem ticked_lower {s : Stroller} : Ticked s (lower s.side) (lower s.run) := by
  refine .inr ⟨?_, ?_⟩ <;> (unfold lower; split <;> split <;> simp_all)

theorem stroller_same {sure : Nat} {r e : Ram} (h : ∀ i ∈ gripCellsAt, e i = r i) : stroller sure e = stroller sure r := by
  have k (i : UInt16) (hi : i ∈ gripCellsAt) : e i = r i := h i hi
  have hL : (hc e).L = (hc r).L := by simp only [hc, HC.L, k 0x71A (by decide), k 0x71C (by decide)]
  have hD : (hc e).D = (hc r).D := by unfold HC.D; rw [hL]; simp only [hc, HC.P, k 0x6D (by decide), k 0x86 (by decide)]
  have hs : (hc e).sub = (hc r).sub := k 0x400 (by decide)
  have hp : pace e = pace r := by unfold pace q32; rw [hL, hD, hs]
  simp only [stroller, readX, hp, k 0x1D (by decide), k 0x33 (by decide), k 0x45 (by decide), k 0x57 (by decide), k 0x700 (by decide), k 0x703 (by decide),
    k 0x705 (by decide), k 0x789 (by decide), k 0x783 (by decide)]

theorem still_cells : ∀ i ∈ ([0x45, 0x400, 0x700, 0x703, 0x71A, 0x71B, 0x71C, 0x71D, 0x70B, 0x723, 0x74E] : List UInt16),
    i ∈ gripCellsAt ∧ i ≠ 0x783 ∧ i ≠ 0x789 ∧ i < 0x800 ∧ inRanges holdRanges i = false := by decide

theorem grips_onward : ∀ p ∈ grips, (p.1, p.2.1, settled p.2.2) ∈ grips ∧ (p.1 = 0x59 → p.2.1 = 1 ∧ (0x67, 2, settled p.2.2) ∈ grips) ∧
    (p.1 ≠ 0x59 → p.1 = 0x67 ∧ p.2.1 = 2) ∧ 0x59 ≤ p.1 ∧ p.1 ≤ 0x6B := by
  intro p hp
  simp only [grips, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, fun h => ?_, fun h => ?_, by decide, by decide⟩ <;>
    first | exact ⟨rfl, by decide⟩ | exact absurd h (by decide) | exact ⟨rfl, rfl⟩ | exact absurd rfl h

/-- `Grip` from what is behind his routine and the cells it leaves alone. -/
theorem grip_again {r b e : Ram} {sc : Cells} (hs : sc ∈ screens) {z : UInt8 × UInt8} (hz : z ∈ sizes) {p : UInt8 × UInt8 × UInt8} (hp : p ∈ grips)
    (old : ∀ d ∈ [(0x70B, VS.set [0]), (0x723, .set locks), (0x74E, .set [1])] ++ sc, d.2.mem (r d.1) = true)
    (post : ∀ d ∈ gripPost z 3 p.1 p.2.1 [p.2.2], d.2.mem (b d.1) = true) (he : ∀ i ∈ gripCellsAt, e i = b i)
    (keep : ∀ i ∈ ([0x71A, 0x71B, 0x71C, 0x71D, 0x70B, 0x723, 0x74E] : List UInt16), e i = r i) (t : e 0x789 ≤ 0x18) (map : MapAt e) : Grip e := by
  refine ⟨t, sc, hs, z, hz, p, hp, fun d hd => ?_⟩
  rcases List.mem_append.1 hd with hd | hd
  rotate_left
  · exact map d hd
  rcases List.mem_append.1 hd with hd | hd
  rotate_left
  · have : d.1 ∈ ([0x71A, 0x71B, 0x71C, 0x71D, 0x70B, 0x723, 0x74E] : List UInt16) := by
      simp only [screens, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> (dsimp only; decide))
    rw [keep _ this]; exact old d (List.mem_append_right _ hd)
  have pb {a : UInt16} {v : VS} (h : (a, v) ∈ gripPost z 3 p.1 p.2.1 [p.2.2]) (ha : a ∈ gripCellsAt) : v.mem (e a) = true := by rw [he a ha]; exact post _ h
  have po {a : UInt16} {v : VS} (h : (a, v) ∈ [(0x70B, VS.set [0]), (0x723, .set locks), (0x74E, .set [1])]) (ha : a ∈ ([0x71A, 0x71B, 0x71C, 0x71D, 0x70B, 0x723, 0x74E] : List UInt16)) :
      v.mem (e a) = true := by rw [keep a ha]; exact old _ (List.mem_append_left _ h)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pb (by simp [gripPost]) (by dsimp only; decide)
  · exact pb (by simp [gripPost]) (by dsimp only; decide)
  · exact pb (by simp [gripPost]) (by dsimp only; decide)
  · exact pb (by simp [gripPost]) (by dsimp only; decide)
  · exact pb (by simp [gripPost]) (by dsimp only; decide)
  · exact pb (by simp [gripPost]) (by dsimp only; decide)
  · exact pb (by simp [gripPost]) (by dsimp only; decide)
  · exact pb (by simp [gripPost]) (by dsimp only; decide)
  · have k : (VS.set [0xFF]).mem (e 0x490) = true := pb (by simp [gripPost]) (by decide)
    have k : e 0x490 = 0xFF := by simpa [VS.mem] using k
    show (VS.set [0xFD, 0xFF]).mem (e 0x490) = true
    rw [k]; decide
  · exact po (by simp) (by dsimp only; decide)
  · exact po (by simp) (by dsimp only; decide)
  · exact po (by simp) (by dsimp only; decide)
  · exact pb (by simp [gripPost]) (by dsimp only; decide)
  · exact pb (by simp [gripPost]) (by dsimp only; decide)

/-- Off the pole at pixel `$C6B`, on the block or 1 or 2 pixels above it. -/
structure Dropped (e : Ram) : Prop where
  spot : e 0x6D = 0x0C ∧ e 0x86 = 0x6B
  st : e 0x1D = 0 ∧ e 0xCE = 0xA0 ∨ e 0x1D = 2 ∧ (e 0xCE = 0x9E ∨ e 0xCE = 0x9F)

section
attribute [local irreducible] poleMap last

/-- **A frame on the pole, for the abstract walk.** -/
theorem Gripped.stroll {push : Bool} {ground sure : Nat} {r e : Ram} (g : Grip r) (k : Gripped r e) (map : MapAt e) :
    (Stroll push ground (stroller sure r) (stroller sure e) ∧ Grip e) ∨ (Stroll push ground (stroller sure r) (stroller ground e) ∧ Dropped e) := by
  obtain ⟨t, sc, hs, z, hz, p, hp, c⟩ := g
  have one {a : UInt16} {v : UInt8} (h : (a, VS.set [v]) ∈ gripCells sc z p.1 p.2.1 [p.2.2]) : r a = v := by simpa [VS.mem] using c _ h
  have sh : Shot r := shot_of hs fun d hd => c d (List.mem_append_left _ (List.mem_append_right _ hd))
  have hung : Hung p.1 p.2.1 r := ⟨one (by simp [gripCells]), one (by simp [gripCells]), ⟨one (by simp [gripCells]), one (by simp [gripCells])⟩,
    ⟨one (by simp [gripCells]), one (by simp [gripCells])⟩⟩
  rcases k with k | ⟨a, b, k1, k2, k3, w, k4⟩
  · refine .inl ⟨by rw [stroller_same k]; exact .paused _, Grip.move ⟨t, sc, hs, z, hz, p, hp, c⟩ (fun i hi _ _ => k i hi) (by rw [k _ (by decide)]; exact t) map⟩
  obtain ⟨z', hz', p', hp', ⟨h1, h2, h3⟩, mv⟩ := w.move
  have ar {i} (hi : i ∈ gripCellsAt) (n1 : i ≠ 0x783) (n2 : i ≠ 0x789) : a i = r i := k1 i hi n1 n2
  have ep : p' = p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [← h1, ar (by decide) (by decide) (by decide)]; exact hung.spot.2
    · rw [← h2, ar (by decide) (by decide) (by decide)]; exact hung.face
    · rw [← h3, ar (by decide) (by decide) (by decide)]; exact one (by simp [gripCells])
  subst ep
  have keep {i} (hi : i ∈ ([0x45, 0x400, 0x700, 0x703, 0x71A, 0x71B, 0x71C, 0x71D, 0x70B, 0x723, 0x74E] : List UInt16)) : e i = r i := by
    obtain ⟨c1, c2, c3, c4, c5⟩ := still_cells i hi
    exact (k4 i c1).trans ((w.same i c4 c5).trans (k1 i c1 c2 c3))
  have q : Unmoved r e := fun i hi => keep (by revert hi; revert i; decide)
  have run : e 0x783 = lower (r 0x783) := (k4 _ (by decide)).trans ((w.same _ (by decide) (by decide)).trans k2)
  have old : ∀ d ∈ [(0x70B, VS.set [0]), (0x723, .set locks), (0x74E, .set [1])] ++ sc, d.2.mem (r d.1) = true := by
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · refine c d (List.mem_append_left _ (List.mem_append_left _ ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
      rcases hd with rfl | rfl | rfl <;> simp
    · exact c d (List.mem_append_left _ (List.mem_append_right _ hd))
  have keep7 : ∀ i ∈ ([0x71A, 0x71B, 0x71C, 0x71D, 0x70B, 0x723, 0x74E] : List UInt16), e i = r i := fun i hi => keep (by revert hi; revert i; decide)
  have time : Ticked (stroller sure r) (a 0x789) (e 0x783) := by rw [k3, run]; exact ticked_lower
  obtain ⟨o1, o2, o3, o4, o5⟩ := grips_onward p' hp
  have after {z : UInt8 × UInt8} {st x f y : UInt8} (post : ∀ d ∈ gripPost z st x f [y], d.2.mem (b d.1) = true) :
      e 0x1D = st ∧ e 0x33 = f ∧ (e 0x57 = 0 ∧ e 0x705 = 0) ∧ (e 0x6D = 0x0C ∧ e 0x86 = x) ∧ e 0xCE = y := by
    have m {i : UInt16} {v : UInt8} (h : (i, VS.set [v]) ∈ gripPost z st x f [y]) (hi : i ∈ gripCellsAt) : e i = v := by
      rw [k4 i hi]; simpa [VS.mem] using post _ h
    exact ⟨m (by simp [gripPost]) (by decide), m (by simp [gripPost]) (by decide), ⟨m (by simp [gripPost]) (by decide), m (by simp [gripPost]) (by decide)⟩,
      ⟨m (by simp [gripPost]) (by decide), m (by simp [gripPost]) (by decide)⟩, m (by simp [gripPost]) (by decide)⟩
  rcases mv with ⟨n0, same, post⟩ | ⟨z0, post⟩
  · obtain ⟨a1, a2, a3, a4, _⟩ := after post
    have e9 : e 0x789 = a 0x789 := (k4 _ (by decide)).trans same
    refine .inl ⟨stroll_hangs hung ⟨a1, a2, a3, a4⟩ sh q o4 o5 (by rw [e9]; exact time) (by rw [e9]; exact n0), ?_⟩
    exact grip_again hs hz' o1 old post k4 keep7 (by rw [e9, k3]; exact lower_le t) map
  · have e9 : e 0x789 = 0x18 := by
      rw [k4 _ (by decide)]; simpa [VS.mem] using post (0x789, .set [0x18]) List.mem_cons_self
    have post : ∀ d ∈ nextPostTail z' p', d.2.mem (b d.1) = true := fun d hd => post d (List.mem_cons_of_mem _ hd)
    unfold nextPostTail at post
    split at post
    · rename_i x59
      obtain ⟨a1, a2, a3, a4, _⟩ := after post
      obtain ⟨f1, n⟩ := o2 x59
      rw [x59, f1] at hung
      exact .inl ⟨stroll_over hung ⟨a1, a2, a3, a4⟩ sh q time z0 e9, grip_again hs hz' n old post k4 keep7 (by rw [e9]; decide) map⟩
    · rename_i x59
      obtain ⟨a1, a2, a3, a4, a5⟩ := after post
      obtain ⟨x67, f2⟩ := o3 x59
      rw [x67, f2] at hung
      have y : (released p'.2.2 = 0 ∧ settled p'.2.2 = 0xA0) ∨ (released p'.2.2 = 2 ∧ (settled p'.2.2 = 0x9E ∨ settled p'.2.2 = 0x9F)) := by
        have : ∀ p ∈ grips, (released p.2.2 = 0 ∧ settled p.2.2 = 0xA0) ∨ (released p.2.2 = 2 ∧ (settled p.2.2 = 0x9E ∨ settled p.2.2 = 0x9F)) := by decide
        exact this p' hp
      refine .inr ⟨stroll_off hung ?_ a3 a2 a4 sh q time z0 e9, a4, by rw [a1, a5]; exact y⟩
      rw [a1]; rcases y with y | y <;> rw [y.1] <;> decide
end

#print axioms Gripped.stroll
end Smb.Level.Surface.Home
