import Smb.Sim.MoveSubs
import Smb.Sim.RunPlay

/-!
# Discharged fields of `Hyps` (the handler run's named segments)

Each theorem here has the type of one `Hyps` field, so `play_run` needs that field no longer. Functional
segments come from their `SegOk` by `fn_stage`; their model functions need `RespM` (they read model cells
only) and `WritesM` (they write model or `Free` cells only), and the run invariant `InvFrame`.

Discharged: `disp0`, `disp1`, `disp2`, `ground`.
-/
namespace Smb.Sim
open Smb.Plan Smb.Model.Play

/-- A table domain checked against the boundaries, all 65,536 PCs at once. -/
theorem dom_of_all {D : UInt16 → Bool} {V : List UInt16}
    (h : (List.range 65536).all (fun n => !D n.toUInt16 || dV V n.toUInt16) = true) :
    ∀ x, D x = true → dV V x = true := by
  intro x hx
  simp only [List.all_eq_true, List.mem_range] at h
  have := h x.toNat (UInt16.toNat_lt _)
  simp only [UInt16.ofNat_toNat, hx, Bool.not_true, Bool.false_or] at this
  exact this

/-- Strengthen a segment's precondition. -/
theorem seg_pre {P P' : Plan.Core → Prop} {D : UInt16 → Bool} {s : UInt16} {Q : Plan.Core → Plan.Core → Prop}
    (h : SegOk P D s Q) (hP : ∀ c, P' c → P c) : SegOk P' D s Q := by
  intro δ _ t hp k hk
  exact h δ t (hP _ hp) k hk

/-! ## Model cells read and written -/

theorem mc {a : UInt16} (h : Mcell a = true := by decide) : Mcell a = true := h

theorem set_respM {f : Ram → Ram} (hf : RespM f) (a : UInt16) (v : UInt8) :
    RespM (fun r => (f r).set a v) := by
  intro r r' h i hi
  have := hf r r' h i hi
  simp only [Ram.set]; split <;> simp [this]

theorem setc_respM (a : UInt16) (v : UInt8) : RespM (fun r => r.set a v) := by
  intro r r' h i hi
  simp only [Ram.set]; split
  · rfl
  · exact h i hi

theorem animApply_respM : RespM animApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  have hin : animOf r = animOf r' := by
    simp only [animOf, e 0x700 mc, e 0x6FC mc, e 0x45 mc, e 0x33 mc, e 0x57 mc, e 0x705 mc, e 0x703 mc]
  unfold animApply
  rw [hin]
  simp only [Ram.set, e i hi]

theorem fricOf_respM {r r' : Ram} (h : AgreeM r r') (lr : UInt8) : fricOf lr r = fricOf lr r' := by
  have e : ∀ a, Mcell a = true → r a = r' a := h
  simp only [fricOf, e 0x490 mc, e 0x57 mc, e 0x705 mc, e 0x702 mc, e 0x701 mc, e 0x456 mc, e 0x450 mc]

theorem fricApply_respM (lr : UInt8) : RespM (fricApply lr) := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  unfold fricApply
  rw [fricOf_respM h lr]
  simp only [Ram.set, e i hi]

theorem mphOf_respM {r r' : Ram} (h : AgreeM r r') : mphOf r = mphOf r' := by
  have e : ∀ a, Mcell a = true → r a = r' a := h
  simp only [mphOf, e 0x70E mc, e 0x57 mc, e 0x400 mc, e 0x86 mc, e 0x6D mc]

theorem mphApply_respM : RespM mphApply := by
  intro r r' h i hi
  have e : ∀ a, Mcell a = true → r a = r' a := h
  unfold mphApply
  rw [mphOf_respM h]
  simp only [Ram.set, e i hi]

theorem onGroundApply_respM : RespM onGroundApply := by
  intro r r' h
  have e0C : r 0x0C = r' 0x0C := h 0x0C mc
  have h1 := animApply_respM r r' h
  have h2 : AgreeM (if r' 0x0C = 0 then animApply r else (animApply r).set 0x33 (r' 0x0C))
      (if r' 0x0C = 0 then animApply r' else (animApply r').set 0x33 (r' 0x0C)) := by
    split
    · exact h1
    · exact setc_respM 0x33 (r' 0x0C) _ _ h1
  have h3 := fricApply_respM (r' 0x0C) _ _ h2
  have h4 := mphApply_respM _ _ h3
  unfold onGroundApply
  simp only [e0C]
  rw [mphOf_respM h3]
  exact setc_respM 0x6FF _ _ _ h4

theorem ne_of_mc {i a : UInt16} (hm : Mcell i = false) (ha : Mcell a = true := by decide) : i ≠ a := by
  rintro rfl; rw [hm] at ha; cases ha

theorem onGroundApply_frame (r : Ram) (i : UInt16) (hm : Mcell i = false) : onGroundApply r i = r i := by
  unfold onGroundApply mphApply fricApply animApply
  have n1 := ne_of_mc (a := 0x6FF) hm
  have n2 := ne_of_mc (a := 0x400) hm
  have n3 := ne_of_mc (a := 0x86) hm
  have n4 := ne_of_mc (a := 0x6D) hm
  have n5 := ne_of_mc (a := 0x705) hm
  have n6 := ne_of_mc (a := 0x57) hm
  have n7 := ne_of_mc (a := 0x700) hm
  have n8 := ne_of_mc (a := 0x33) hm
  have n9 := ne_of_mc (a := 0x70C) hm
  have n10 := ne_of_mc (a := 0x703) hm
  have n11 := ne_of_mc (a := 0x45) hm
  simp only [Ram.set, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, ite_false]
  split <;> simp [Ram.set, n8, n9, n10, n11, n5, n6]

theorem onGroundApply_writesM : WritesM onGroundApply :=
  ⟨fun r i hm _ _ => onGroundApply_frame r i hm, fun r => by rw [onGroundApply_frame r 0x778 (by decide)]⟩

theorem set789_writesM : WritesM (fun r => r.set 0x789 0x18) :=
  ⟨fun r i hm _ _ => by simp [Ram.set, ne_of_mc (a := 0x789) hm], fun r => by simp [Ram.set]⟩

/-! ## The discharged fields -/

theorem dom_D0 : (List.range 65536).all (fun n => !(!(tabD0.at n.toUInt16).isEmpty) || dV [0xB33E, 0xB35A] n.toUInt16) = true := by
  native_decide
theorem dom_D1 : (List.range 65536).all (fun n => !(!(tabD1.at n.toUInt16).isEmpty) || dV [0xB33E, 0xB376] n.toUInt16) = true := by
  native_decide
theorem dom_D2 : (List.range 65536).all (fun n => !(!(tabD2.at n.toUInt16).isEmpty) || dV [0xB33E, 0xB36D] n.toUInt16) = true := by
  native_decide
theorem dom_OG : (List.range 65536).all (fun n => !(!(tabOG.at n.toUInt16).isEmpty) || dV [0xB35A, 0xB36C] n.toUInt16) = true := by
  native_decide

section
variable {Inv : Ram → Prop}

theorem done_disp0 (hK : FnKeeps Inv (fun r => r.set 0x789 0x18)) : ∀ r, r 0x70B = 0 → r 0x1D = 0 → StSeg Inv r 0xB33E 0xF5 (r.set 0x789 0x18) 0xB35A 0xF5 :=
  fun r h0 h1 => fn_stage (C := fun x => x 0x70B = 0 ∧ x 0x1D = 0) (f := fun r => r.set 0x789 0x18)
    dispOnGround_seg (dom_of_all dom_D0) (setc_respM _ _) hK
    (fun x hx _ => ⟨(hx 0x70B mc).trans h0, (hx 0x1D mc).trans h1⟩)

theorem done_disp1 (hK : FnKeeps Inv (fun r => r.set 0x789 0x18)) : ∀ r, r 0x70B = 0 → r 0x1D = 1 → StSeg Inv r 0xB33E 0xF5 (r.set 0x789 0x18) 0xB376 0xF5 :=
  fun r h0 h1 => fn_stage (C := fun x => x 0x70B = 0 ∧ x 0x1D = 1) (f := fun r => r.set 0x789 0x18)
    dispJumpSwim_seg (dom_of_all dom_D1) (setc_respM _ _) hK
    (fun x hx _ => ⟨(hx 0x70B mc).trans h0, (hx 0x1D mc).trans h1⟩)

theorem done_disp2 (hK : FnKeeps Inv (fun r => r.set 0x789 0x18)) : ∀ r, r 0x70B = 0 → r 0x1D = 2 → StSeg Inv r 0xB33E 0xF5 (r.set 0x789 0x18) 0xB36D 0xF5 :=
  fun r h0 h1 => fn_stage (C := fun x => x 0x70B = 0 ∧ x 0x1D = 2) (f := fun r => r.set 0x789 0x18)
    dispFalling_seg (dom_of_all dom_D2) (setc_respM _ _) hK
    (fun x hx _ => ⟨(hx 0x70B mc).trans h0, (hx 0x1D mc).trans h1⟩)

theorem done_ground (hK : FnKeeps Inv onGroundApply) : ∀ r, StSeg Inv r 0xB35A 0xF5 (onGroundApply r) 0xB36C 0xF5 :=
  fun _ => fn_stage (C := fun _ => True) (seg_pre onGround_seg (fun _ h => h.1)) (dom_of_all dom_OG)
    onGroundApply_respM hK (fun _ _ _ => trivial)

end

end Smb.Sim
