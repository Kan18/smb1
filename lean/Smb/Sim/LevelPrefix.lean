import Smb.Sim.LeafS

/-! Instruction-boundary preservation of the three RAM bytes used to detect departure
from world 1-1. The bound observes these bytes even on a handler that never returns. -/
namespace Smb.Sim.LevelPrefix
open Smb.Plan Smb.Hardware Smb.Model.Play Smb.Sim.Leaf Smb.Abs Smb.Slice

def cells : List UInt16 := [0x770, 0x75F, 0x75C]

def Same (r r' : Ram) : Prop := ∀ a ∈ cells, r' a = r a

theorem Same.trans {r s t : Ram} (h : Same r s) (h' : Same s t) : Same r t :=
  fun a ha => (h' a ha).trans (h a ha)

theorem Same.left {r s : Ram} (h : Same r s) : leftRam s = leftRam r := by
  simp only [leftRam, h 0x770 (by decide), h 0x75F (by decide), h 0x75C (by decide)]

/-- Includes the first visit to the stop and applies to a nonterminating run. -/
def Until (P : Plan.Core → Prop) (stop : UInt16) : Prop :=
  ∀ δ [Device δ] (t : Mach δ), P t.core → ∀ k, (∀ j < k, pcAt t j ≠ stop) →
    Same t.p.ram (Mach.run k t).p.ram

theorem Until.pre {P Q : Plan.Core → Prop} {b} (u : Until P b) (h : ∀ c, Q c → P c) :
    Until Q b := fun δ _ t ht => u δ t (h _ ht)

theorem Until.then {P Q : Plan.Core → Prop} {a b : UInt16} {D : UInt16 → Bool}
    {Z : Plan.Core → Plan.Core → Prop} (u : Until P a) (v : Until Q b)
    (seg : SegOk P D a Z) (link : ∀ x y, P x → Z x y → Q y) : Until P b := by
  intro δ _ t hp k hk
  by_cases ex : ∃ j ≤ k, pcAt t j = a
  · obtain ⟨j, hj, hit, first⟩ := Slice.first_hit k ex
    have q := link _ _ hp ((seg δ t hp j first).2.2 hit)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Smb.Mach.mach_run_add]
    exact (u δ t hp j first).trans (v δ _ q d (fun i hi => by
      rw [← pcAt_add]; exact hk _ (by omega)))
  · exact u δ t hp k (fun j hj eq => ex ⟨j,Nat.le_of_lt hj,eq⟩)

/-- Every cell the box table protects agrees with entry RAM at *every*
instruction boundary through the first stop. -/
theorem protected_of_spec (L : Spec) (checked : L.check = true) {δ} [Device δ]
    (t : Mach δ) (atSite : At L.site L.s t.core) (regs : L.R t.p.regs) (entry : L.P t.p.ram)
    (k : Nat) (first : ∀ j < k, pcAt t j ≠ L.stop) :
    ∀ a, L.cfg.protFn a = true → (Mach.run k t).p.ram a = t.p.ram a := by
  obtain ⟨cs,hcs,hp⟩ := entry
  simp only [Spec.check, Bool.and_eq_true, beq_iff_eq] at checked
  have hc : Smb.Mach.checkM Slice.rom L.cfg.exitFn L.cfg.protFn G0 L.T = true := by simp only [checked]
  have he : L.cfg.exit = [L.stop] := by simp only [checked]
  have en : L.alts.all (fun bs => entryIn G0 L.T (L.entry bs)) = true := by simp only [checked]
  have start : Smb.Mach.MInv Slice.rom L.cfg.protFn G0 t.p.ram L.T t :=
    ⟨atSite.code, inv_of_entry (List.all_eq_true.mp en cs hcs) (entry_holds L atSite regs hp)⟩
  have inv := (minv_run hc rfl rfl t start k (fun j hj => by
    rw [Config.C.exitFn,he]; simpa [pcAt] using first j hj)).1
  obtain ⟨_,_,box⟩ := inv.2
  exact box.frame

theorem of_spec (L : Spec) (checked : L.check = true) (protectedCells : cells.all L.cfg.protFn = true) :
    Until (fun c => At L.site L.s c ∧ L.R c.p.regs ∧ L.P c.p.ram) L.stop := by
  intro δ _ t ht k hk a ha
  exact protected_of_spec L checked t ht.1 ht.2.1 ht.2.2 k hk a (List.all_eq_true.mp protectedCells a ha)

end Smb.Sim.LevelPrefix
