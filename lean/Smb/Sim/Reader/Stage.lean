import Smb.Sim.Reader.Call
import Smb.Sim.Stage

/-!
# R2 in staged form: the `Hyps.updateScreen` field from `leaf_updateScreen`

`stage_updateScreen`: given that the run invariant before the call gives `USPre lim1 lim2`, and that the invariant
after follows from `USPost` and the leaf's frame (`LeafOk`'s clause), the call at `$80C3` is a staged segment
`StSeg2 I I' r 0x80C3 0xFC r 0x80C6 0xFC` that leaves the model RAM alone. This is what replaces
`done_updateScreen` (the empty-buffer spike leaf). `committed_call` gives the `Committed` part of the second
obligation.
-/
namespace Smb.Sim.Reader
open Smb Smb.Plan Smb.Sim

theorem stack_range {a : UInt16} (h : stackArea 0xFC (3 + 2) a) : 0x1F8 ≤ a ∧ a ≤ 0x1FC := by
  obtain ⟨h1, h2⟩ := h
  simp at h1 h2
  exact ⟨UInt16.le_iff_toNat_le.mpr (by simp; omega), UInt16.le_iff_toNat_le.mpr (by simp; omega)⟩

theorem mcell_out {i : UInt16} (h : Mcell i = true) :
    i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 0x778 ∧ ¬ (0x1F8 ≤ i ∧ i ≤ 0x1FC) := by
  revert h; simp only [Mcell]; bv_decide

theorem dom_out (a : UInt16) (h : callDom a = true) : dV [0x80C3, 0x80C6] a = true := by
  simp only [dV, Bool.or_eq_true, Bool.not_eq_true']
  by_cases hb : Bnd a = true
  · right
    simp only [Bnd, bndList, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [callDom, inReader, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases hb with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e |
      e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;> revert h <;> decide
  · left; simpa using hb

/-- **The staged UpdateScreen call**, from R2's leaf. -/
theorem stage_updateScreen {I I' : Ram → Prop} (lim1 lim2 : Nat) (hP : ∀ x, I x → USPre lim1 lim2 x)
    (hK : ∀ x y, I x → USPost x y →
      (∀ a : UInt16, a < 0x800 → usF a = false → ¬ stackArea 0xFC (3 + 2) a → y a = x a) → I' y)
    (r : Ram) : StSeg2 I I' r 0x80C3 0xFC r 0x80C6 0xFC := by
  unfold StSeg2 Run
  refine seg_mono (P := Stage I r 0x80C3 0xFC) ?_ dom_out (fun _ _ _ h => h)
  intro δ _ t hp k hk
  obtain ⟨hb, hg, hq⟩ := leaf_updateScreen lim1 lim2 δ t ⟨hp.here, by decide, hP _ hp.inv⟩ k hk
  refine ⟨hb, hg, fun e => ?_⟩
  obtain ⟨hat, hQ, hfr⟩ := hq e
  refine ⟨hat, fun i hi => ?_, hK _ _ hp.inv hQ hfr, fun e he => by simp [frameS] at he⟩
  obtain ⟨o0, o1, o2, o3⟩ := mcell_out hi
  rw [hfr i (Mcell_lt hi) (by simp [usF, o0, o1, o2]) (fun hs => o3 (stack_range hs))]
  exact hp.agree i hi

end Smb.Sim.Reader
