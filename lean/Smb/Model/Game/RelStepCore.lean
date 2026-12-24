import Smb.Hardware.Final
import Smb.Model.Game.RelStepCertified
import Smb.Sim.Leaf.OkCore

/-!
# Sound-clean relational game model and top-level 1-1 assembly

`coreCertifiedModel w` uses `HandlerEntryOkCore` (identical to `HandlerEntryOk`, replacing the
unused `flame`/`sri` checks of `c_sound` with the proved sound leaf's precondition `spec_sound.P`).
`cpuCleanBound_of_wideRows_core` reduces `CpuCleanBound 1943` cleanly to `SimulatesR` and `BoundR`
over `coreCertifiedModel`, with `Boot.Start` discharged by `initial_core_ok`.
-/
namespace Smb.Model.Game
open Smb.Plan Smb.Sim Smb.Sim.Leaf.Ok

def coreCertifiedModel (w : WideRows) : RelModel := relModel w HandlerEntryOkCore

theorem coreCertified_start (w : WideRows) {c : Plan.Core} (h : Smb.Boot.Start c) :
    (coreCertifiedModel w).Ok c ∧ ∃ g, (coreCertifiedModel w).Abs c g ∧ (coreCertifiedModel w).Init g :=
  initial_core_ok h

theorem pathR_relModel_congr {w : WideRows} {ok₁ ok₂ : Plan.Core → Prop} {g g' : Game} {n : Nat}
    (h : PathR (relModel w ok₁) g n g') : PathR (relModel w ok₂) g n g' :=
  match h with
  | .nil _ => .nil _
  | .snoc p step => .snoc (pathR_relModel_congr p) step

/-- `coreCertifiedModel w` has the exact same `Game`, `step`, `Abs`, and `Init` as
`certifiedModel w`, so any `BoundR` theorem transports directly between them. -/
theorem boundR_core_iff (w : WideRows) (N : Nat) :
    BoundR (coreCertifiedModel w) N ↔ BoundR (certifiedModel w) N :=
  ⟨fun h g₀ g n b hi hp hx => h g₀ g n b hi (pathR_relModel_congr hp) hx,
   fun h g₀ g n b hi hp hx => h g₀ g n b hi (pathR_relModel_congr hp) hx⟩

theorem cpuCleanBound_of_wideRows_core (rows : WideRows)
    (simulation : SimulatesR (coreCertifiedModel rows) Smb.Hardware.RegPc)
    (timing : BoundR (coreCertifiedModel rows) 1910) : CpuCleanBound 1943 :=
  cpuCleanBound_1943_rel (coreCertifiedModel rows) Smb.Boot.Start Smb.Hardware.RegPc
    Smb.Hardware.hardware simulation (fun _ => coreCertified_start rows) timing

#print axioms coreCertified_start
#print axioms boundR_core_iff
#print axioms cpuCleanBound_of_wideRows_core
end Smb.Model.Game
