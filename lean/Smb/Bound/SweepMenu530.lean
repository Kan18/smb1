import Smb.Bound.SweepMenuAll
import Smb.Bound.SweepDemoLink
import Smb.Bound.SweepStreamLink
import Smb.Bound.SweepLate491
import Smb.Bound.SweepLate503
import Smb.Bound.SweepLate511
import Smb.Bound.SweepLate516
import Smb.Bound.SweepLate519
import Smb.Bound.SweepLate522
import Smb.Bound.SweepLate525
import Smb.Bound.SweepLate528
import Smb.Bound.SweepLate530

/-!
# First control before charge 530

Continues `SweepMenuAll` from charge 478, where the menu's demo timer can first run out. Nine
more windows follow the waiting menu, the demo, a reset by Start or Select in the demo and the
title load after it. From 503 on, a reloaded title copies PPU data into the screen buffer, so
those windows use the `streamed` order. A game started from a reloaded title that no row of
`masks` covers stays in the timed windows; it cannot reach control by 530. So the entry
condition is still `Landing`.
-/
namespace Smb.Bound.Sweep.Late
open Smb.Plan Smb.Level Smb.Level.Pipe

theorem reach491 : Passage Via initialLayer front491 491 491 :=
  reach478.comp (m := 13) (demo_pass delivers_landing (by decide) time491)

theorem reach503 : Passage Via initialLayer front503 503 503 :=
  reach491.comp (m := 12) (demo_pass delivers_landing (by decide) time503)

theorem reach511 : Passage Via initialLayer front511 511 511 :=
  reach503.comp (m := 8) (stream_pass delivers_landing (by decide) time511)

theorem reach516 : Passage Via initialLayer front516 516 516 :=
  reach511.comp (m := 5) (stream_pass delivers_landing (by decide) time516)

theorem reach519 : Passage Via initialLayer front519 519 519 :=
  reach516.comp (m := 3) (stream_pass delivers_landing (by decide) time519)

theorem reach522 : Passage Via initialLayer front522 522 522 :=
  reach519.comp (m := 3) (stream_pass delivers_landing (by decide) time522)

theorem reach525 : Passage Via initialLayer front525 525 525 :=
  reach522.comp (m := 3) (stream_pass delivers_landing (by decide) time525)

theorem reach528 : Passage Via initialLayer front528 528 528 :=
  reach525.comp (m := 3) (stream_pass delivers_landing (by decide) time528)

theorem reach530 : Passage Via initialLayer front530 530 530 :=
  reach528.comp (m := 2) (stream_pass delivers_landing (by decide) time530)

theorem first530 {c d : Plan.Core} {k : Nat} (boot : Boot.Start c)
    (path : Until pipeSpec playable 0 c k d)
    (hit : control d.p.ram) (short : k < 530) : 163 ≤ k ∧ Landing d := by
  have no : NotControllable c := by
    intro h
    have bad := Batches.no_control (E := playable) boot .start h
    omega
  exact reach530.first_hybrid persist idle (fun _ z => z.controls) boot no path hit short

theorem before_first530 (S : Spec) (out : ∀ r, pipeSpec.out r = false → S.out r = false) :
    Leg S 530 (Seed initialLayer) (Arrived 163 Landing) :=
  reach530.hybrid_leg persist (by decide) S out

#print axioms first530
#print axioms before_first530
end Smb.Bound.Sweep.Late
