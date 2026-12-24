import Smb.Bound.SweepPhysical
import Smb.Bound.SweepZoneAll
import Smb.Bound.SweepMenu184
import Smb.Bound.SweepMenu268
import Smb.Bound.SweepMenu352
import Smb.Bound.SweepMenu436
import Smb.Bound.SweepMenu478

/-!
# Physical title safety and first-control payload across arbitrary long pauses

The menu itself is checked only to the stated deadline. Once a start
is admitted into the static zone, the closure applies for any number of
further handlers, including pauses. No theorem here assumes that every
player starts or eventually unpauses.
-/
namespace Smb.Bound.Sweep.Late
open Smb.Plan Smb.Level Smb.Level.Pipe

abbrev Via := Hybrid 163 Landing masks

theorem persist : Trapped Landing masks masks := menu_closure delivers_landing valid

theorem reach163 : Passage Via initialLayer Batches.at163 163 163 :=
  Batches.landTotal.passage Via 163

theorem stay184 : Passage Via Batches.at163 front184 184 21 :=
  menu_pass delivers_landing (by decide) time184

theorem reach184 : Passage Via initialLayer front184 184 184 :=
  reach163.comp (m := 21) stay184

theorem stay268 : Passage Via front184 front268 268 84 :=
  menu_pass delivers_landing (by decide) time268

theorem reach268 : Passage Via initialLayer front268 268 268 :=
  reach184.comp (m := 84) stay268

theorem stay352 : Passage Via front268 front352 352 84 :=
  menu_pass delivers_landing (by decide) time352

theorem reach352 : Passage Via initialLayer front352 352 352 :=
  reach268.comp (m := 84) stay352

theorem stay436 : Passage Via front352 front436 436 84 :=
  menu_pass delivers_landing (by decide) time436

theorem reach436 : Passage Via initialLayer front436 436 436 :=
  reach352.comp (m := 84) stay436

theorem stay478 : Passage Via front436 front478 478 42 :=
  menu_pass delivers_landing (by decide) time478

theorem reach478 : Passage Via initialLayer front478 478 478 :=
  reach436.comp (m := 42) stay478

theorem first {c d : Plan.Core} {k : Nat} (boot : Boot.Start c)
    (path : Until pipeSpec playable 0 c k d)
    (hit : control d.p.ram) (short : k < 478) : 163 ≤ k ∧ Landing d := by
  have no : NotControllable c := by
    intro h
    have bad := Batches.no_control (E := playable) boot .start h
    omega
  exact reach478.first_hybrid persist idle (fun _ z => z.controls) boot no path hit short

theorem before_first (S : Spec) (out : ∀ r, pipeSpec.out r = false → S.out r = false) :
    Leg S 478 (Seed initialLayer) (Arrived 163 Landing) :=
  reach478.hybrid_leg persist (by decide) S out

#print axioms first
#print axioms before_first
end Smb.Bound.Sweep.Late
