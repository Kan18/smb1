import Smb.Sim.Detour
import Smb.Sim.RunC

/-!
# A detour for clean runs

`seg_detour` (`Smb.Sim.Detour`) with one change: the precondition `PH` of the detour piece may also use a fact `C`
of the state where the run enters the detour, which the caller supplies at every state of the run before `k`
(`seg_detourC`). With `C := cleanRam` (the no-overflow assumption) this gives a `RunC` (`runC_detour`): the
head-hit branch of `PlayerBGCollision` needs the buffer offset bound `$300 ≤ $34` where it is entered.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware

/-- `seg_detour` where entering the detour may use `C` of the state there; `C` is given for every state before
`k`. -/
theorem seg_detourC {Pre PH P₂ : Plan.Core → Prop} {C : Plan.Core → Prop} {D₁ DH D₂ E : UInt16 → Bool}
    {stop c d : UInt16} {Q₁ QH : Plan.Core → Plan.Core → Prop} {Post : Plan.Core → Plan.Core → Prop}
    (h₁ : SegE Pre D₁ E Q₁) (hE : ∀ a, E a = true → a = stop ∨ a = c) (hEs : E stop = true)
    (hEc : E c = true) (hcs : c ≠ stop)
    (hQs : ∀ x y, Pre x → Q₁ x y → y.p.regs.pc = stop → EndOk y)
    (hH : SegOk PH DH d QH) (hlH : ∀ x y, Pre x → Q₁ x y → y.p.regs.pc = c → C y → PH y)
    (hHs : DH stop = false)
    (h₂ : SegOk P₂ D₂ stop (fun _ z => EndOk z)) (hl₂ : ∀ y z, PH y → QH y z → P₂ z)
    (hpost : ∀ (δ : Type) [Device δ] (t : Mach δ), Pre t.core → ∀ k, (∀ j, j < k → pcAt t j ≠ stop) →
      pcAt t k = stop → EndOk (Mach.run k t).core → Post t.core (Mach.run k t).core)
    (δ : Type) [Device δ] (t : Mach δ) (hp : Pre t.core) (k : Nat) (hk : ∀ j, j < k → pcAt t j ≠ stop)
    (hC : ∀ j, j < k → C (Mach.run j t).core) :
    (Mach.run k t).p.bad = false ∧
      (∀ j, j < k → Good t j ∧ (D₁ (pcAt t j) || pcAt t j == c || DH (pcAt t j) || pcAt t j == d ||
        D₂ (pcAt t j)) = true) ∧
      (pcAt t k = stop → Post t.core (Mach.run k t).core) := by
  classical
  by_cases hhit : ∃ j, j < k ∧ pcAt t j = c
  · obtain ⟨j₁, hj₁k', hj₁, hmin⟩ := Smb.Slice.first_hit (P := fun j => pcAt t j = c) k (by
      obtain ⟨j, hj, h⟩ := hhit; exact ⟨j, Nat.le_of_lt hj, h⟩)
    have hj₁k : j₁ < k := by
      rcases Nat.lt_or_ge j₁ k with h | h
      · exact h
      · exfalso; obtain ⟨j, hj, h'⟩ := hhit; exact hmin j (by omega) h'
    have hE₁ : ∀ j, j < j₁ → E (pcAt t j) = false := by
      intro j hj
      cases he : E (pcAt t j) with
      | false => rfl
      | true =>
        rcases hE _ he with h | h
        · exact absurd h (hk j (by omega))
        · exact absurd h (hmin j hj)
    obtain ⟨b₁, g₁, q₁⟩ := h₁ δ t hp j₁ hE₁
    have hq₁ := q₁ (by rw [hj₁]; exact hEc)
    have hpH : PH (Mach.run j₁ t).core := hlH _ _ hp hq₁ hj₁ (hC j₁ hj₁k)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hj₁k)
    by_cases hhit2 : ∃ j, j ≤ n ∧ pcAt (Mach.run j₁ t) j = d
    · obtain ⟨j₂, hj₂n, hj₂, hmin2⟩ := Smb.Slice.first_hit n hhit2
      obtain ⟨bH, gH, qH⟩ := hH δ (Mach.run j₁ t) hpH j₂ (fun j hj => hmin2 j hj)
      have hp₂ : P₂ (Mach.run j₂ (Mach.run j₁ t)).core := hl₂ _ _ hpH (qH hj₂)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj₂n
      have hk₂ : ∀ j, j < m → pcAt (Mach.run j₂ (Mach.run j₁ t)) j ≠ stop := fun j hj => by
        rw [← pcAt_add, ← pcAt_add]; exact hk _ (by omega)
      obtain ⟨b₂, g₂, q₂⟩ := h₂ δ _ hp₂ m hk₂
      have hrun : Mach.run (j₁ + (j₂ + m)) t = Mach.run m (Mach.run j₂ (Mach.run j₁ t)) := by
        rw [Smb.Mach.mach_run_add, Smb.Mach.mach_run_add]
      refine ⟨by rw [hrun]; exact b₂, fun j hj => ?_, fun hs => ?_⟩
      · rcases Nat.lt_or_ge j j₁ with hlt | hge
        · obtain ⟨g, dm⟩ := g₁ j hlt
          exact ⟨g, by simp [dm]⟩
        obtain ⟨e₁, rfl⟩ := Nat.exists_eq_add_of_le hge
        rcases Nat.lt_or_ge e₁ j₂ with hlt2 | hge2
        · obtain ⟨g, dm⟩ := gH e₁ hlt2
          refine ⟨(good_add t j₁ e₁).2 g, ?_⟩
          rw [pcAt_add]; simp [dm]
        obtain ⟨e₂, rfl⟩ := Nat.exists_eq_add_of_le hge2
        obtain ⟨g, dm⟩ := g₂ e₂ (by omega)
        refine ⟨(good_add t j₁ (j₂ + e₂)).2 ((good_add _ j₂ e₂).2 g), ?_⟩
        rw [pcAt_add, pcAt_add]; simp [dm]
      · refine hpost δ t hp _ hk hs ?_
        rw [hrun]
        rw [pcAt_add, pcAt_add] at hs
        exact q₂ hs
    · have hkH : ∀ j, j < n → pcAt (Mach.run j₁ t) j ≠ d := fun j hj h => hhit2 ⟨j, by omega, h⟩
      obtain ⟨bH, gH, -⟩ := hH δ (Mach.run j₁ t) hpH n hkH
      refine ⟨by rw [Smb.Mach.mach_run_add]; exact bH, fun j hj => ?_, fun hs => ?_⟩
      · rcases Nat.lt_or_ge j j₁ with hlt | hge
        · obtain ⟨g, dm⟩ := g₁ j hlt
          exact ⟨g, by simp [dm]⟩
        obtain ⟨e₁, rfl⟩ := Nat.exists_eq_add_of_le hge
        obtain ⟨g, dm⟩ := gH e₁ (by omega)
        refine ⟨(good_add t j₁ e₁).2 g, ?_⟩
        rw [pcAt_add]; simp [dm]
      · exfalso
        rw [pcAt_add] at hs
        have hnd : pcAt (Mach.run j₁ t) n ≠ d := fun h => hhit2 ⟨n, Nat.le_refl _, h⟩
        obtain ⟨-, gH', -⟩ := hH δ (Mach.run j₁ t) hpH (n + 1) (fun j hj => by
          rcases Nat.lt_or_ge j n with h | h
          · exact hkH j h
          · have : j = n := by omega
            subst this; exact hnd)
        have := (gH' n (by omega)).2
        rw [hs, hHs] at this; cases this
  · -- `c` is not visited before `k`: the table covers everything
    have hE₁ : ∀ j, j < k → E (pcAt t j) = false := by
      intro j hj
      cases he : E (pcAt t j) with
      | false => rfl
      | true =>
        rcases hE _ he with h | h
        · exact absurd h (hk j hj)
        · exact absurd ⟨j, hj, h⟩ hhit
    obtain ⟨b₁, g₁, q₁⟩ := h₁ δ t hp k hE₁
    refine ⟨b₁, fun j hj => ⟨(g₁ j hj).1, by simp [(g₁ j hj).2]⟩, fun hs => ?_⟩
    exact hpost δ t hp k hk hs (hQs _ _ hp (q₁ (by rw [hs]; exact hEs)) hs)

/-- **A detour for clean runs**: `seg_detourC` with `C := cleanRam`, as a `RunC` with domain `dV V`. -/
theorem runC_detour {Pre PH P₂ : Plan.Core → Prop} {D₁ DH D₂ E : UInt16 → Bool}
    {stop c d : UInt16} {Q₁ QH : Plan.Core → Plan.Core → Prop} {Post : Plan.Core → Prop} {V : List UInt16}
    (h₁ : SegE Pre D₁ E Q₁) (hE : ∀ a, E a = true → a = stop ∨ a = c) (hEs : E stop = true)
    (hEc : E c = true) (hcs : c ≠ stop)
    (hQs : ∀ x y, Pre x → Q₁ x y → y.p.regs.pc = stop → EndOk y)
    (hH : SegOk PH DH d QH)
    (hlH : ∀ x y, Pre x → Q₁ x y → y.p.regs.pc = c → cleanRam y.p.ram = true → PH y)
    (hHs : DH stop = false)
    (h₂ : SegOk P₂ D₂ stop (fun _ z => EndOk z)) (hl₂ : ∀ y z, PH y → QH y z → P₂ z)
    (hpost : ∀ (δ : Type) [Device δ] (t : Mach δ), Pre t.core → ∀ k, (∀ j, j < k → pcAt t j ≠ stop) →
      pcAt t k = stop → EndOk (Mach.run k t).core → Post (Mach.run k t).core)
    (hD : ∀ a, (D₁ a || a == c || DH a || a == d || D₂ a) = true → dV V a = true) :
    RunC Pre V stop Post := by
  intro δ _ t hp k hk hcl
  have A := fun n hn hC => seg_detourC (C := fun y => cleanRam y.p.ram = true) (Post := fun _ y => Post y)
    h₁ hE hEs hEc hcs hQs hH hlH hHs h₂ hl₂ (fun δ _ t hp k hk hs he => hpost δ t hp k hk hs he) δ t hp n hn hC
  obtain ⟨b, g, q⟩ := A k hk (fun j hj => hcl j (Nat.le_of_lt hj))
  refine ⟨b, fun j hj => (g j hj).1, fun j hj => ?_, q⟩
  rcases Nat.lt_or_ge j k with hlt | hge
  · exact Or.inl (hD _ (g j hlt).2)
  · have hj : j = k := by omega
    subst hj
    by_cases hs : pcAt t j = stop
    · exact Or.inr hs
    · obtain ⟨-, g', -⟩ := A (j + 1) (fun i hi => by
        rcases Nat.lt_or_ge i j with h | h
        · exact hk i h
        · have : i = j := by omega
          subst this; exact hs) (fun i hi => hcl i (by omega))
      exact Or.inl (hD _ (g' j (by omega)).2)

end Smb.Sim
