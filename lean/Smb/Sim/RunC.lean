import Smb.Sim.Stage
import Smb.Plan.Interface

/-!
# Run pieces under the no-overflow assumption

`Simulates` (`Smb.Plan.Interface`) is stated for runs that are `Clean`: both VRAM-buffer offsets are within
their limits (`cleanRam`) at every instruction boundary. That is an **assumption** (the goal's no-overflow
restriction), not something the run re-establishes, so it is not a clause of the run invariant. `RunC` is `Run`
for runs that are clean up to the instruction considered; a segment that needs the bound (the game timer's tick,
which prints at `$301 + [$300]`) is proved as a `RunC`, using `cleanRam` at its first state.

`RunC` also states the domain at the last instruction boundary itself (`j ≤ k`): that is what lets two pieces be
chained without asking for cleanliness one step past `k`. `Run.toC` turns every `Run` into a `RunC`.
-/
namespace Smb.Sim
open Smb.Plan Smb.Hardware

/-- A run piece for clean runs. -/
def RunC (P : Plan.Core → Prop) (V : List UInt16) (b : UInt16) (Q : Plan.Core → Prop) : Prop :=
  ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), P t.core → ∀ k, (∀ j, j < k → pcAt t j ≠ b) →
    (∀ j, j ≤ k → cleanRam (Plan.Mach.run j t).p.ram = true) →
    (Plan.Mach.run k t).p.bad = false ∧ (∀ j, j < k → Good t j) ∧
    (∀ j, j ≤ k → dV V (pcAt t j) = true ∨ pcAt t j = b) ∧ (pcAt t k = b → Q (Plan.Mach.run k t).core)

/-- Every run piece is one for clean runs. -/
theorem Run.toC {P Q : Plan.Core → Prop} {V : List UInt16} {b : UInt16} (h : Run P V b Q) : RunC P V b Q := by
  intro δ _ t hp k hk _
  obtain ⟨b1, g, q⟩ := h δ t hp k hk
  refine ⟨b1, fun j hj => (g j hj).1, fun j hj => ?_, q⟩
  rcases Nat.lt_or_ge j k with hlt | hge
  · exact Or.inl (g j hlt).2
  · have hj : j = k := by omega
    subst hj
    by_cases hb : pcAt t j = b
    · exact Or.inr hb
    · obtain ⟨-, g', -⟩ := h δ t hp (j + 1) (fun i hi => by
        rcases Nat.lt_or_ge i j with h | h
        · exact hk i h
        · have : i = j := by omega
          subst this; exact hb)
      exact Or.inl (g' j (by omega)).2

theorem dV_left {V W : List UInt16} {b a : UInt16} (h : dV V a = true) : dV (W ++ b :: V) a = true := by
  simp only [dV, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem, List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))

theorem dV_right {V W : List UInt16} {b a : UInt16} (h : dV W a = true) : dV (W ++ b :: V) a = true := by
  simp only [dV, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem, List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem dV_mid {V W : List UInt16} {b : UInt16} : dV (W ++ b :: V) b = true := by
  simp [dV]

/-- **Chaining** two pieces for clean runs. -/
theorem RunC.then {P Q₁ Q₂ : Plan.Core → Prop} {V W : List UInt16} {b c : UInt16}
    (h₁ : RunC P V b Q₁) (h₂ : RunC Q₁ W c Q₂)
    (hb : (Bnd c && !V.contains c && b != c) = true := by decide) : RunC P (W ++ b :: V) c Q₂ := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hb
  obtain ⟨⟨hc, hv⟩, hne⟩ := hb
  intro δ _ t hp k hk hcl
  by_cases hhit : ∃ j, j ≤ k ∧ pcAt t j = b
  · classical
    obtain ⟨j₁, hj₁k, hj₁, hmin⟩ := Smb.Slice.first_hit k hhit
    obtain ⟨b₁, g₁, d₁, q₁⟩ := h₁ δ t hp j₁ (fun j hj => hmin j hj) (fun j hj => hcl j (by omega))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj₁k
    have hk₂ : ∀ j, j < d → pcAt (Plan.Mach.run j₁ t) j ≠ c := fun j hj => by
      rw [← pcAt_add]; exact hk _ (by omega)
    have hcl₂ : ∀ j, j ≤ d → cleanRam (Plan.Mach.run j (Plan.Mach.run j₁ t)).p.ram = true := fun j hj => by
      rw [← Smb.Mach.mach_run_add]; exact hcl _ (by omega)
    obtain ⟨b₂, g₂, d₂, q₂⟩ := h₂ δ (Plan.Mach.run j₁ t) (q₁ hj₁) d hk₂ hcl₂
    refine ⟨by rw [Smb.Mach.mach_run_add]; exact b₂, fun j hj => ?_, fun j hj => ?_, fun hs => ?_⟩
    · rcases Nat.lt_or_ge j j₁ with hlt | hge
      · exact g₁ j hlt
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hge
        exact (good_add t j₁ e).2 (g₂ e (by omega))
    · rcases Nat.lt_or_ge j j₁ with hlt | hge
      · rcases d₁ j (by omega) with h | h
        · exact Or.inl (dV_left h)
        · rw [h]; exact Or.inl dV_mid
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hge
        rw [pcAt_add]
        rcases d₂ e (by omega) with h | h
        · exact Or.inl (dV_right h)
        · exact Or.inr h
    · rw [pcAt_add] at hs
      rw [Smb.Mach.mach_run_add]; exact q₂ hs
  · have hk₁ : ∀ j, j < k → pcAt t j ≠ b := fun j hj h => hhit ⟨j, by omega, h⟩
    obtain ⟨b₁, g₁, d₁, -⟩ := h₁ δ t hp k hk₁ hcl
    have hd : ∀ j, j ≤ k → dV V (pcAt t j) = true := fun j hj => by
      rcases d₁ j hj with h | h
      · exact h
      · exact absurd ⟨j, hj, h⟩ hhit
    refine ⟨b₁, g₁, fun j hj => Or.inl (dV_left (hd j hj)), fun hs => ?_⟩
    exfalso
    have := hd k (Nat.le_refl _)
    rw [hs] at this
    simp only [dV, hc, Bool.not_true, Bool.false_or, List.contains_iff_mem] at this
    rw [List.contains_iff_mem.mpr this] at hv
    cases hv

theorem RunC.dom {P Q : Plan.Core → Prop} {V W : List UInt16} {b : UInt16}
    (h : RunC P V b Q) (hVW : (V.all fun a => W.contains a) = true) : RunC P W b Q := by
  intro δ _ t hp k hk hcl
  obtain ⟨b1, g, d, q⟩ := h δ t hp k hk hcl
  refine ⟨b1, g, fun j hj => ?_, q⟩
  rcases d j hj with h | h
  · left
    simp only [List.all_eq_true] at hVW
    simp only [dV, Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (hVW _ (List.contains_iff_mem.mp h))
  · exact Or.inr h

theorem RunC.post {P Q Q' : Plan.Core → Prop} {V : List UInt16} {b : UInt16} (h : RunC P V b Q)
    (hQ : ∀ c, Q c → Q' c) : RunC P V b Q' := by
  intro δ _ t hp k hk hcl
  obtain ⟨b1, g, d, q⟩ := h δ t hp k hk hcl
  exact ⟨b1, g, d, fun e => hQ _ (q e)⟩

theorem RunC.ex {Q₁ Q₂ : UInt8 → UInt8 → Plan.Core → Prop} {W : List UInt16} {c : UInt16}
    (h : ∀ j₁ j₂, RunC (Q₁ j₁ j₂) W c (Q₂ j₁ j₂)) :
    RunC (fun c => ∃ j₁ j₂, Q₁ j₁ j₂ c) W c (fun c => ∃ j₁ j₂, Q₂ j₁ j₂ c) := by
  intro δ _ t ⟨j₁, j₂, hp⟩ k hk hcl
  obtain ⟨b1, g, d, q⟩ := h j₁ j₂ δ t hp k hk hcl
  exact ⟨b1, g, d, fun e => ⟨j₁, j₂, q e⟩⟩

/-- A piece proved from a clean first state is a piece for clean runs. -/
theorem RunC.of_clean {P Q : Plan.Core → Prop} {V : List UInt16} {b : UInt16}
    (h : Run (fun c => P c ∧ cleanRam c.p.ram = true) V b Q) : RunC P V b Q := by
  intro δ _ t hp k hk hcl
  exact (Run.toC h) δ t ⟨hp, hcl 0 (Nat.zero_le _)⟩ k hk hcl

/-- A staged segment that needs the buffer bound at its start. -/
def StSegC (Inv : Model.Play.Ram → Prop) (r : Model.Play.Ram) (a : UInt16) (s : UInt8) (r' : Model.Play.Ram) (b : UInt16) (s' : UInt8) : Prop :=
  RunC (Stage Inv r a s) [a, b] b (Stage Inv r' b s')

end Smb.Sim
