import Smb.Exec.LaunchOk
import Smb.Bound.Opening33Ram
import Std.Tactic.BVDecide

/-!
# What the launch check says about the real step

`Smb.Exec.Launch` runs a copy of `Opening33.stepX` and `stopped` over classes of inputs. Here: the copy is the step
(`stepL_eq`, `stoppedL_eq`); every input acts as one of its class (`ground_cls`, `air_cls`); and the check's layers bound
every run of the model (`layer_step`). `Launch` is the invariant they give frame by frame, and `Launch.move` its step.
-/
namespace Smb.Level.Play
open Smb.Model.Play Smb.Exec.Launch
open Smb.Bound.Opening33 (X stepX stopped forward)

/-! ## The copy is the step -/

def ofX (x : X) : LX := ⟨x.v, x.f, x.face, x.md, x.xa, x.rs⟩

theorem ofX_inj {x y : X} (h : ofX x = ofX y) : x = y := by
  cases x; cases y; simp only [ofX, LX.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl

theorem stepL_eq (x : X) (st lr area ab timer engine sb coll : UInt8) :
    stepL (ofX x) st lr area ab timer engine sb coll = ofX (stepX x st lr area ab timer engine sb coll) := by
  cases x
  simp only [stepL, stepX, ofX]
  split <;> rfl

theorem stoppedL_eq (x : X) (v : UInt8) : stoppedL (ofX x) v = ofX (stopped x v) := rfl

theorem forwardL_eq (v : UInt8) : forwardL v = (forward v).toNat := by
  unfold forwardL forward
  split <;> simp

theorem allowL_eq (v : UInt8) : allowL v = if 0 < forward v then (forward v).toNat * 16 else 256 := by
  unfold allowL
  rw [forwardL_eq]
  have : (0 < (forward v).toNat) = (0 < forward v) := by
    simp only [UInt16.lt_iff_toNat_lt, UInt16.toNat_zero]
  simp only [this]

/-! ## Classes of inputs -/

/-- The class of `$6FC`: bits 0-2 and 6, and bit 3 for any of bits 3-5. -/
def cls (sb : UInt8) : UInt8 := (sb &&& 0x47) ||| (if sb &&& 0x38 != 0 then 8 else 0)

/-- The class of `$783`: whether it is 0. -/
def tcls (t : UInt8) : UInt8 := if t = 0 then 0 else 1

theorem xext {x y : X} (h1 : x.v = y.v) (h2 : x.f = y.f) (h3 : x.face = y.face) (h4 : x.md = y.md) (h5 : x.xa = y.xa)
    (h6 : x.rs = y.rs) : x = y := by
  cases x; cases y; simp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- On the ground the step sees `$6FC` only through its class, `$783` only through whether it is 0, `$490` only through
its two low bits (all set here), and `$74E` only through whether it is 0. -/
theorem ground_cls (x : X) (sb timer coll area : UInt8) (hc : coll &&& 3 = 3) (ha : area ≠ 0) :
    stepX x 0 (lrOf sb) area (sb &&& 0xC0) timer 8 sb coll =
      stepX x 0 (lrOf (cls sb)) 1 (cls sb &&& 0xC0) (tcls timer) 8 (cls sb) 3 := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  apply xext <;> simp only [stepX, xPhysics, animSpeed, imposeFriction, tbl3, lrOf, cls, tcls, bne] <;> bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- In the air the step sees neither `$6FC`, `$0A` nor `$783`, `$1D` only through whether it is 0, and `$490` only with
`$0C`. -/
theorem air_cls (x : X) (st lr ab timer sb coll area : UInt8) (hs : st ≠ 0) (hl : lr ≤ 3) (hc : coll &&& 3 = 3)
    (ha : area ≠ 0) : stepX x st lr area ab timer 8 sb coll = stepX x 1 lr 1 0 0 8 0 3 := by
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  apply xext <;> simp only [stepX, xPhysics, animSpeed, imposeFriction, tbl3, bne] <;> bv_decide

theorem pads_eq : pads = [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E, 0x0F,
    0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4C, 0x4D, 0x4E, 0x4F] := by decide

theorem cls_mem (sb : UInt8) : cls sb ∈ pads := by
  have h : cls sb &&& 0xB0 = 0 := by unfold cls; bv_decide
  rw [pads_eq]
  generalize cls sb = c at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  bv_decide

theorem tcls_mem (t : UInt8) : tcls t = 0 ∨ tcls t = 1 := by unfold tcls; split <;> simp

/-! ## The frames of the model the real frame is -/

/-- The frames of certain air after a frame with his routine, `$1D` being `st` at `X_Physics`: on the ground he stays
there or jumps, and a jump lasts 21 frames at least; in the air the counter goes down, and from 1 he may land or not. -/
def airNext (a : Nat) (st : UInt8) (a' : Nat) : Prop :=
  if a = 0 then (if st = 0 then a' = 0 else a' = 20) else a' ∈ airAfter a

theorem lr_mem {lr : UInt8} (h : lr ≤ 3) : lr ∈ ([0, 1, 2, 3] : List UInt8) := by
  have : lr = 0 ∨ lr = 1 ∨ lr = 2 ∨ lr = 3 := by bv_decide
  simpa using this

theorem ground_mem {x : X} {sb timer coll area : UInt8} (hc : coll &&& 3 = 3) (ha : area ≠ 0) :
    ofX (stepX x 0 (lrOf sb) area (sb &&& 0xC0) timer 8 sb coll) ∈ groundYs (ofX x) := by
  rw [ground_cls x sb timer coll area hc ha, ← stepL_eq]
  unfold groundYs
  refine List.mem_flatMap.2 ⟨cls sb, cls_mem sb, ?_⟩
  rcases tcls_mem timer with h | h <;> rw [h] <;> simp

theorem air_mem {x : X} {st lr ab timer sb coll area : UInt8} (hs : st ≠ 0) (hl : lr ≤ 3) (hc : coll &&& 3 = 3)
    (ha : area ≠ 0) : ofX (stepX x st lr area ab timer 8 sb coll) ∈ airYs (ofX x) := by
  rw [air_cls x st lr ab timer sb coll area hs hl hc ha, ← stepL_eq]
  exact List.mem_map.2 ⟨lr, lr_mem hl, rfl⟩

/-- **A frame with his routine is a frame of the model.** `y` is the speed after the routine, `w` what the rest of the
frame leaves of it. -/
theorem routine_succ {x : X} {a a' : Nat} {st lr area ab timer sb coll w : UInt8}
    (hc : coll &&& 3 = 3) (ha : area ≠ 0) (ground : st = 0 → lr = lrOf sb ∧ ab = sb &&& 0xC0) (air : st ≠ 0 → lr ≤ 3)
    (cnt : a ≠ 0 → st ≠ 0) (next : airNext a st a') {y : X} (hy : y = stepX x st lr area ab timer 8 sb coll)
    (hw : w = y.v ∨ w = 0) :
    (⟨ofX (stopped y w), a'⟩, allowL y.v) ∈ succ ⟨ofX x, a⟩ := by
  have key : ∃ as, (ofX y, as) ∈ moves ⟨ofX x, a⟩ ∧ a' ∈ as := by
    unfold moves airNext at *
    by_cases a0 : a = 0
    · simp only [a0, ite_true] at next ⊢
      by_cases s0 : st = 0
      · simp only [s0, ite_true] at next
        obtain ⟨hl, hab⟩ := ground s0
        subst hl hab s0
        refine ⟨[0], List.mem_append_left _ (List.mem_map.2 ⟨_, ?_, rfl⟩), by simp [next]⟩
        rw [hy]; exact ground_mem hc ha
      · simp only [s0, ite_false] at next
        refine ⟨[20], List.mem_append_right _ (List.mem_map.2 ⟨_, ?_, rfl⟩), by simp [next]⟩
        rw [hy]; exact air_mem s0 (air s0) hc ha
    · simp only [a0, ite_false] at next ⊢
      have s0 := cnt a0
      exact ⟨airAfter a, List.mem_map.2 ⟨_, by rw [hy]; exact air_mem s0 (air s0) hc ha, rfl⟩, next⟩
  obtain ⟨as, hm, ha'⟩ := key
  have hw' : w ∈ stopsOf (ofX y).v := by
    unfold stopsOf ofX
    simp only
    split
    · rename_i h0; rcases hw with rfl | rfl <;> simp [h0]
    · rcases hw with rfl | rfl <;> simp
  unfold succ
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨(ofX y, as), hm, List.mem_flatMap.2 ⟨w, hw', List.mem_map.2 ⟨a', ha', ?_⟩⟩⟩)
  rfl

/-- The frames of certain air after a frame without his routine: the same, or in the air as after a frame of air. -/
def idleNext (a a' : Nat) : Prop := a' = a ∨ (a ≠ 0 ∧ a' ∈ airAfter a)

/-- A frame without his routine is a frame of the model. -/
theorem idle_succ {x : LX} {a a' : Nat} (h : idleNext a a') : (⟨x, a'⟩, 0) ∈ succ ⟨x, a⟩ := by
  unfold succ idles
  apply List.mem_append_left
  rcases h with rfl | ⟨h0, h⟩
  · exact List.mem_map.2 ⟨⟨x, a'⟩, by split <;> simp, rfl⟩
  · simp only [h0, ite_false]
    exact List.mem_map.2 ⟨⟨x, a'⟩, List.mem_cons_of_mem _ (List.mem_map.2 ⟨a', h, rfl⟩), rfl⟩

theorem allowL_le {v : UInt8} (h : Smb.Bound.SpeedLink.speedOk v = true) : allowL v ≤ 640 := by
  have hv := v.toNat_lt
  simp only [Smb.Bound.SpeedLink.speedOk, Bool.or_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
  unfold allowL forwardL
  simp only [UInt8.lt_iff_toNat_lt] at *
  split <;> split <;> simp_all <;> omega

/-! ## What the check gives -/

theorem foldl_mem (L : List (LS × Nat)) (m0 : Std.HashMap LS Nat) {t : LS} {r : Nat}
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

theorem toMap_mem {n : Layer} {t : LS} {r : Nat} (h : (toMap n)[t]? = some r) : (t, r) ∈ n.toList := by
  unfold toMap at h
  rw [← Array.foldl_toList] at h
  rcases foldl_mem _ _ h with h1 | h1
  · simp at h1
  · exact h1

/-- The layers of the check. -/
abbrev launchLayers : Array Layer := layers starts goal frames

theorem verified_parts (v : verified starts goal frames = true) :
    launchLayers[0]! = starts ∧ (∀ i, i < frames → layerOk goal (frames - i - 1) launchLayers[i]! launchLayers[i+1]! = true) ∧
      launchLayers[frames]!.isEmpty = true := by
  unfold verified at v
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at v
  exact ⟨v.1.1.2, v.1.2, v.2⟩

/-- Every step from an entry of layer `i` lands on an entry of layer `i + 1` with at least its gain, or cannot beat the goal
in the frames left. -/
theorem layer_step (v : verified starts goal frames = true) {i : Nat} (hi : i < frames) {s : LS} {g : Nat}
    (hs : (s, g) ∈ launchLayers[i]!.toList) {t : LS} {d : Nat} (ht : (t, d) ∈ succ s) :
    (∃ g', (t, g') ∈ launchLayers[i+1]!.toList ∧ g + d ≤ g') ∨ g + d + 640 * (frames - i - 1) ≤ goal := by
  have hl := (verified_parts v).2.1 i hi
  simp only [layerOk] at hl
  rw [← Array.all_toList, List.all_eq_true] at hl
  have h := List.all_eq_true.1 (hl (s, g) hs) (t, d) ht
  simp only [stepOk, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inr h
  · split at h
    · rename_i r hr
      exact .inl ⟨r, toMap_mem hr, by simpa using h⟩
    · simp at h

/-! ## The invariant -/

/-- **Mario in frame `i` of the launch**, at `pace` `p` with the speed cells `x` and `a` frames of air certain: his moving
direction is right if he moves right, and `(x, a)` is in layer `i` with a gain that covers `p - base`, or he cannot beat
`base + goal` any more even at 640 a frame. -/
def Launch (base i p : Nat) (x : X) (a : Nat) : Prop :=
  (0 < forward x.v → x.md = 1) ∧
    ((∃ g, (⟨ofX x, a⟩, g) ∈ launchLayers[i]!.toList ∧ p ≤ base + g) ∨ p + 640 * (frames - i) ≤ base + goal)

/-- Where play begins. -/
theorem Launch.start {base p : Nat} {x : X} (hx : ofX x = start.x) (hp : p ≤ base) : Launch base 0 p x 0 := by
  have v := (verified_parts launch_ok).1
  refine ⟨fun h => ?_, .inl ⟨0, ?_, by omega⟩⟩
  · have hv : x.v = 0 := congrArg LX.v hx
    simp [forward, hv] at h
  · rw [v, hx]; exact List.mem_singleton.2 rfl

/-- **One frame of the launch.** `(x', a')` is a frame of the model from `(x, a)` with the gain `d`; `pace` grows by at most
`d`, and by at most 640. -/
theorem Launch.move {base i p p' : Nat} {x x' : X} {a a' d : Nat} (h : Launch base i p x a) (hi : i < frames)
    (ht : (⟨ofX x', a'⟩, d) ∈ succ ⟨ofX x, a⟩) (dir : 0 < forward x'.v → x'.md = 1) (hp : p' ≤ p + d)
    (h640 : p' ≤ p + 640) : Launch base (i + 1) p' x' a' := by
  refine ⟨dir, ?_⟩
  rcases h.2 with ⟨g, hg, pg⟩ | h2
  · rcases layer_step launch_ok hi hg ht with ⟨g', hg', le⟩ | le
    · exact .inl ⟨g', hg', by omega⟩
    · exact .inr (by omega)
  · exact .inr (by omega)

/-- At the end of the launch, `pace` is at most `base + goal`. -/
theorem Launch.done {base p : Nat} {x : X} {a : Nat} (h : Launch base frames p x a) : p ≤ base + goal := by
  rcases h.2 with ⟨g, hg, _⟩ | h2
  · have e := (verified_parts launch_ok).2.2
    simp only [Array.isEmpty_iff] at e
    rw [e] at hg
    simp at hg
  · simp at h2; exact h2

#print axioms stepL_eq
#print axioms ground_cls
#print axioms air_cls
#print axioms routine_succ
#print axioms Launch.move
#print axioms Launch.done

end Smb.Level.Play
