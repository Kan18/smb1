import Smb.Level.Play.LaunchStep
import Smb.Exec.Launch366Ok

/-!
# Mario's first 366 frames, from his speed cells alone

`Paced` is one frame as his speed cells and his position see it, with nothing about terrain, jumps or the level: `$1D`,
`$490`, `$783` and the buttons are free in every frame. `Pace366 i x p` holds after `i` frames from rest facing right at
40 pixels or less (`Pace366.start`), goes on with every `Paced` frame (`Pace366.move`), and keeps him short of pixel 916
up to frame 366 (`Pace366.short`). The first 27 frames are the compiled layers of `Smb.Exec.Launch366`; after them
640 a frame is enough.
-/
namespace Smb.Level.Play
open Smb.Model.Play Smb.Exec.Launch
open Smb.Bound.SpeedLink (speedOk)
open Smb.Bound.Opening33 (X stepX stopped)

/-- One frame as Mario's speed cells `x` and position `p` (1/256 pixel) see it. In the first case his movement does not
run: the moving direction may be set from the speed, he may be stopped, and he may be moved by up to a pixel. -/
def Paced (x : X) (p : Nat) (x' : X) (p' : Nat) : Prop :=
  ((x' = { x with v := x'.v } ∨ x' = stopped x x'.v) ∧ (x'.v = x.v ∨ x'.v = 0) ∧ p' ≤ p + 256) ∨
  ∃ st lr ab timer sb coll area : UInt8, ∃ y : X, area ≠ 0 ∧
    (st = 0 → lr = lrOf sb ∧ ab = sb &&& 0xC0) ∧ (st ≠ 0 → lr ≤ 3) ∧
    y = stepX x st lr area ab timer 8 sb coll ∧ speedOk y.v = true ∧
    (x'.v = y.v ∨ x'.v = 0) ∧ x' = stopped y x'.v ∧ p' ≤ p + allowL y.v

/-! ## Every frame is one of the check's -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- `ground_cls` for any `$490`: the step sees it only as `$0C & $490`. -/
theorem ground_any (x : X) (sb timer coll area : UInt8) (ha : area ≠ 0) :
    stepX x 0 (lrOf sb) area (sb &&& 0xC0) timer 8 sb coll =
      stepX x 0 (lrOf (cls sb)) 1 (cls sb &&& 0xC0) (tcls timer) 8 (cls sb) (coll &&& lrOf (cls sb)) := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  apply xext <;> simp only [stepX, xPhysics, animSpeed, imposeFriction, tbl3, lrOf, cls, tcls, bne] <;> bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- `air_cls` for any `$490`. -/
theorem air_any (x : X) (st lr ab timer sb coll area : UInt8) (hs : st ≠ 0) (ha : area ≠ 0) :
    stepX x st lr area ab timer 8 sb coll = stepX x 1 lr 1 0 0 8 0 (coll &&& lr) := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  apply xext <;> simp only [stepX, xPhysics, animSpeed, imposeFriction, tbl3, bne] <;> bv_decide

theorem colls_mem {lr : UInt8} (coll : UInt8) (h : lr ≤ 3) : coll &&& lr ∈ colls lr := by
  unfold colls
  refine List.mem_filter.2 ⟨lr_mem (by bv_decide), ?_⟩
  rw [beq_iff_eq]; bv_decide

theorem lrOf_le (sb : UInt8) : lrOf sb ≤ 3 := by unfold lrOf; bv_decide

theorem ground_any_mem {x : X} {sb timer coll area : UInt8} (ha : area ≠ 0) :
    ofX (stepX x 0 (lrOf sb) area (sb &&& 0xC0) timer 8 sb coll) ∈ groundAny (ofX x) := by
  rw [ground_any x sb timer coll area ha, ← stepL_eq]
  unfold groundAny
  refine List.mem_flatMap.2 ⟨cls sb, cls_mem sb, List.mem_flatMap.2 ⟨tcls timer, ?_, ?_⟩⟩
  · rcases tcls_mem timer with h | h <;> simp [h]
  · exact List.mem_map.2 ⟨_, colls_mem coll (lrOf_le _), rfl⟩

theorem air_any_mem {x : X} {st lr ab timer sb coll area : UInt8} (hs : st ≠ 0) (hl : lr ≤ 3) (ha : area ≠ 0) :
    ofX (stepX x st lr area ab timer 8 sb coll) ∈ airAny (ofX x) := by
  rw [air_any x st lr ab timer sb coll area hs ha, ← stepL_eq]
  exact List.mem_flatMap.2 ⟨lr, lr_mem hl, List.mem_map.2 ⟨_, colls_mem coll hl, rfl⟩⟩

/-- A `Paced` frame is a frame of the check, and gains at most 640. -/
theorem Paced.succ {x x' : X} {p p' : Nat} (h : Paced x p x' p') :
    ∃ d, (ofX x', d) ∈ succAny (ofX x) ∧ p' ≤ p + d ∧ d ≤ 640 := by
  rcases h with ⟨hx, hv, hp⟩ | ⟨st, lr, ab, timer, sb, coll, area, y, ha, ground, air, hy, ok, hw, hx, hp⟩
  · refine ⟨256, List.mem_append_left _ ?_, hp, by decide⟩
    generalize x'.v = w at hx hv
    unfold idleAny
    rcases hx with rfl | rfl <;> rcases hv with rfl | rfl
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
    · exact .tail _ (.tail _ (.tail _ (.head _)))
  · refine ⟨allowL y.v, List.mem_append_right _ (List.mem_flatMap.2 ⟨ofX y, ?_, ?_⟩), hp, allowL_le ok⟩
    · by_cases s0 : st = 0
      · obtain ⟨rfl, rfl⟩ := ground s0
        subst s0
        rw [hy]; exact List.mem_append_left _ (ground_any_mem ha)
      · rw [hy]; exact List.mem_append_right _ (air_any_mem s0 (air s0) ha)
    · refine List.mem_map.2 ⟨x'.v, ?_, ?_⟩
      · show x'.v ∈ stopsOf y.v
        unfold stopsOf
        split
        · rename_i h0; rcases hw with h | h <;> simp [h, h0]
        · rcases hw with h | h <;> simp [h]
      · rw [stoppedL_eq, ← hx]; rfl

/-! ## What the check gives -/

theorem foldlX_mem (L : List (LX × Nat)) (m0 : Std.HashMap LX Nat) {t : LX} {r : Nat}
    (h : (L.foldl (fun m e => m.insert e.1 e.2) m0)[t]? = some r) : m0[t]? = some r ∨ (t, r) ∈ L := by
  induction L generalizing m0 with
  | nil => exact Or.inl h
  | cons a L ih =>
    rcases ih _ h with h1 | h1
    · rw [Std.HashMap.getElem?_insert] at h1
      split at h1
      · rename_i he
        have h2 : a.1 = t := eq_of_beq he
        have h3 : a.2 = r := Option.some.inj h1
        right
        rw [List.mem_cons]
        left
        cases a
        simp_all
      · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)

theorem toMapX_mem {n : XLayer} {t : LX} {r : Nat} (h : (toMapX n)[t]? = some r) : (t, r) ∈ n.toList := by
  unfold toMapX at h
  rw [← Array.foldl_toList] at h
  rcases foldlX_mem _ _ h with h1 | h1
  · simp at h1
  · exact h1

/-- The layers of the check. -/
abbrev layers366 : Array XLayer := layersX starts366 goal366 frames366

theorem verifiedX_parts (v : verifiedX starts366 goal366 frames366 = true) :
    layers366[0]! = starts366 ∧
      (∀ i, i < frames366 → layerOkX goal366 (frames366 - i - 1) layers366[i]! layers366[i+1]! = true) ∧
      layers366[frames366]!.isEmpty = true := by
  unfold verifiedX at v
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at v
  exact ⟨v.1.1, v.1.2, v.2⟩

theorem layerX_step (v : verifiedX starts366 goal366 frames366 = true) {i : Nat} (hi : i < frames366) {s : LX} {g : Nat}
    (hs : (s, g) ∈ layers366[i]!.toList) {t : LX} {d : Nat} (ht : (t, d) ∈ succAny s) :
    (∃ g', (t, g') ∈ layers366[i+1]!.toList ∧ g + d ≤ g') ∨ g + d + 640 * (frames366 - i - 1) ≤ goal366 := by
  have hl := (verifiedX_parts v).2.1 i hi
  simp only [layerOkX] at hl
  rw [← Array.all_toList, List.all_eq_true] at hl
  have h := List.all_eq_true.1 (hl (s, g) hs) (t, d) ht
  simp only [stepOkX, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inr h
  · split at h
    · rename_i r hr
      exact .inl ⟨r, toMapX_mem hr, by simpa using h⟩
    · simp at h

/-! ## The invariant -/

/-- **Mario `i` frames after the start**, at position `p` (1/256 pixel) with the speed cells `x`: he has made at most 640 a
frame, and he is in layer `i` of the check with a gain that covers `p`, or 640 a frame up to frame 366 does not get him
to pixel 916. -/
def Pace366 (i : Nat) (x : X) (p : Nat) : Prop :=
  p ≤ 40 * 256 + 640 * i ∧
    ((i ≤ frames366 ∧ ∃ g, (ofX x, g) ∈ layers366[i]!.toList ∧ p ≤ 40 * 256 + g) ∨ p + 640 * (366 - i) < 916 * 256)

/-- At rest, facing right, moving direction 0 and no fraction of speed. -/
theorem Pace366.start {x : X} {p : Nat} (hx : x = ⟨0, 0, 1, 0, 0, 0⟩) (hp : p ≤ 40 * 256) : Pace366 0 x p := by
  refine ⟨by omega, .inl ⟨by decide, 0, ?_, by omega⟩⟩
  rw [(verifiedX_parts launch366_ok).1, hx]
  exact List.mem_singleton.2 rfl

/-- **One frame.** -/
theorem Pace366.move {i p p' : Nat} {x x' : X} (h : Pace366 i x p) (f : Paced x p x' p') (hi : i < 366) :
    Pace366 (i + 1) x' p' := by
  obtain ⟨d, hd, hp, d640⟩ := f.succ
  obtain ⟨far, h⟩ := h
  refine ⟨by omega, ?_⟩
  rcases h with ⟨i27, g, hg, pg⟩ | h
  · have hi27 : i < frames366 := by
      rcases Nat.lt_or_eq_of_le i27 with h | h
      · exact h
      · have e := (verifiedX_parts launch366_ok).2.2
        simp only [Array.isEmpty_iff] at e
        rw [h, e] at hg
        simp at hg
    rcases layerX_step launch366_ok hi27 hg hd with ⟨g', hg', le⟩ | le
    · exact .inl ⟨hi27, g', hg', by omega⟩
    · right
      simp only [frames366, goal366] at le hi27
      omega
  · exact .inr (by omega)

/-- **Up to frame 366 he is short of pixel 916.** -/
theorem Pace366.short {i p : Nat} {x : X} (h : Pace366 i x p) (_ : i ≤ 366) : p < 916 * 256 := by
  obtain ⟨far, ⟨i27, _⟩ | h⟩ := h
  · simp only [frames366] at i27; omega
  · omega

#print axioms Pace366.start
#print axioms Pace366.move
#print axioms Pace366.short

end Smb.Level.Play
