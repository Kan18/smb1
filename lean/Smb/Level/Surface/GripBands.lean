import Smb.Level.Surface.GripStart

/-!
# A long check of a trip in pieces

Behind an `.each` cut `Area.tripOk` goes on with each box by itself. `Area.boxesTo` is what it does up to the first such cut, with the boxes there; `Area.tripOk_boxes`: then the boxes can be checked one by one,
each in its own module. Here: the first half in `last`, which goes on behind his movement with one box for each of the four bands of his place.
-/
namespace Smb.Level.Surface.Grip
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride

/-- Up to the first `.each` cut: the boxes behind it, if all is well up to there. -/
def _root_.Smb.Level.Play.Area.boxesTo (A : Area) (hints : String) (last : Option (UInt16 × List Box)) :
    Option UInt8 → Follow → List (Play.Kind × Cut × Follow) → List Box → List Box → Option (List Box)
  | _, _, [], _, _ => none
  | root, m, j :: js, E, pend =>
    let r := A.tripRes hints root m (waits (last.map (·.1)) ((j :: js).map fun j => (j.1, j.2.1.pc))) E pend
    let now := r.2.filter (·.pc == j.2.1.pc)
    let rest := r.2.filter (·.pc != j.2.1.pc)
    if r.1 && now.all j.2.1.pre && (j.1 == .opt || rest.isEmpty) then
      if j.1 == .each then if rest.isEmpty then some (now.flatMap j.2.1.after) else none
      else if j.2.2.solo then none else A.boxesTo hints last (some j.2.1.root) j.2.2 js (now.flatMap j.2.1.after) rest
    else none
/-- The first `.each` cut: the root and the mode behind it, and the cuts that are left. -/
def eachIn : List (Play.Kind × Cut × Follow) → Option (UInt8 × Follow × List (Play.Kind × Cut × Follow))
  | [] => none
  | j :: js => if j.1 == .each then some (j.2.1.root, j.2.2, js) else eachIn js

theorem tripOk_boxes {A : Area} {hints : String} {last : Option (UInt16 × List Box)} {u : UInt8} {m' : Follow} {js' : List (Play.Kind × Cut × Follow)} {bs : List Box} :
    ∀ (js : List (Play.Kind × Cut × Follow)) (root : Option UInt8) (m : Follow) (E pend : List Box), A.boxesTo hints last root m js E pend = some bs → eachIn js = some (u, m', js') →
      (∀ b ∈ bs, A.tripOk hints last (some u) m' js' [b] [] = true) → A.tripOk hints last root m js E pend = true
  | [], _, _, _, _, h, _, _ => by cases h
  | j :: js, root, m, E, pend, h, e, k => by
    unfold Area.boxesTo at h
    unfold eachIn at e
    unfold Area.tripOk
    simp only at h ⊢
    split at h
    · rename_i g
      rw [g, Bool.true_and]
      by_cases w : (j.1 == .each) = true
      · rw [w] at h e
        simp only [ite_true] at h e
        split at h
        · rename_i q
          obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa using e
          obtain rfl := Option.some.inj h
          rw [w, Bool.true_or, ite_eq_left rfl, q, Bool.true_or, Bool.and_true]
          exact List.all_eq_true.2 k
        · cases h
      · have w : (j.1 == .each) = false := by simpa using w
        rw [w] at h e
        simp only [Bool.false_eq_true, ite_false] at h e
        split at h
        · cases h
        · rename_i q
          have q : j.2.2.solo = false := by simpa using q
          rw [w, q, Bool.or_false, ite_eq_right (by decide)]
          exact tripOk_boxes js _ _ _ _ h e k
    · cases h

/-! ## The bands -/

def bands : Option (List Box) := last.boxesTo headText (some (0xAEF6, ends)) none sightWait (cuts2 head) [gateBox st] []
/-- The check of box `i`. -/
def BandOk (i : Nat) : Prop := (((bands.getD []).drop i).take 1).all (fun b => last.tripOk headText (some (0xAEF6, ends)) (some 0xFF) (withMore [0x755] (lockHolds (moving []))) (cuts2 (head.drop 4)) [b] []) = true
instance (i : Nat) : Decidable (BandOk i) := by unfold BandOk; infer_instance

set_option maxRecDepth 100000 in
theorem bands_four : bands.isSome = true ∧ (bands.getD []).length ≤ 4 := by native_decide

theorem head_ok (h : ∀ i < 4, BandOk i) : last.tripOk headText (some (0xAEF6, ends)) none sightWait (cuts2 head) [gateBox st] [] = true := by
  obtain ⟨b, n⟩ := bands_four
  obtain ⟨bs, e⟩ := Option.isSome_iff_exists.1 b
  refine tripOk_boxes _ _ _ _ _ e (u := 0xFF) rfl fun x hx => ?_
  rw [e, Option.getD_some] at n
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have k := h i (by omega)
  unfold BandOk at k
  rw [e, Option.getD_some, List.drop_eq_getElem_cons hi] at k
  exact List.all_eq_true.1 k _ List.mem_cons_self

end Smb.Level.Surface.Grip
