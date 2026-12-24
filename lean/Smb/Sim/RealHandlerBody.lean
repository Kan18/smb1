import Smb.Sim.HandlerRunW
import Smb.Sim.EntryPrologueSuffix

/-! The real wide body, entered immediately after the store that disables NMIs. -/
namespace Smb.Sim.RealHandler
open Smb.Plan Smb.Model.Play
variable {E : Type} {Inv : E → Ram → Prop} {E₀ E₁ E₂ : Ram → Prop} {lim1 lim2 : Nat} {G : Fns0W E}

def TailOut (F : FnsW E) (Inv : E → Ram → Prop) (e : E) (r : Ram) (c : Plan.Core) : Prop :=
  ∃ j₁ j₂, ∃ o ∈ playStepW F j₁ j₂ e r, Stage (Inv o.2) o.1 0x8178 0xFB c

theorem body (PG : PlayKeepsG G) (A : ∀ e, FactsW (fun x => inPlay x = true) (Inv e) E₀ E₁ E₂ lim1 lim2)
    (L : LinksW Inv G) (O : SegsW Inv E₀ E₁ G) (e : E) (r : Ram) :
    RunC (Stage (fun x => Inv e x ∧ E₀ x) r 0x808F 0xFC)
      ((VT ++ VH) ++ 0x80AB :: [0x808F, 0x80AB]) 0x8178 (TailOut G.full Inv e r) := by
  have H := hypsW_of_open plCells_inPlay (fun _ h => h) A L O
  exact (Run.toC (EntryPrologue.suffix (A e).pSh1 (A e).kSh1 r)).then
    (play_runW_from_80AB H (playKeepsW_full PG) e r)

#print axioms body
end Smb.Sim.RealHandler
