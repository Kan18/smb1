import Smb.Hardware.Main
import Smb.Hardware.BootHyp
import Smb.Hardware.CycHyp
import Smb.Hardware.HBodyHyp
import Smb.Hardware.ClockHyp
import Smb.Hardware.FixProof

/-!
# `Hardware Boot.Start RegPc`, with no hypotheses

The nine NES hypotheses of `Hyp.lean`, each proved:
`HClock`, `HVblUp` (`ClockHyp`), `HPro`, `HRead`, `HWait`, `HEntry` (`FixProof`), `HBody`
(`HBodyHyp`), `HCyc` (`CycHyp`), `HBoot` (`BootHyp`).
-/
namespace Smb.Hardware

theorem hyps : Hyps :=
  ⟨hClock, hVblUp, FixProof.hPro, hBody, FixProof.hRead, FixProof.hWait, FixProof.hEntry, CycHyp.hCyc,
    BootHyp.hBoot⟩

theorem hardware : Plan.Hardware Boot.Start RegPc := Main.hardware hyps

/-- The NES side for any goal and any timed invariant (`Main.timed_of`), with no hypotheses left. -/
theorem timed (S : Smb.Level.Spec) (G : Nat → Plan.Core → Prop) (T : Nat) (h1 : ∀ c, Boot.Start c → G 0 c)
    (h2 : ∀ q (t : Plan.Mach Tape), q < T → G q t.core → ∀ k, t.Inside k → S.Clean t k →
      (Plan.Mach.run k t).p.bad = false ∧ RegPc Tape t k ∧ S.out (Plan.Mach.run k t).p.ram = false)
    (h3 : ∀ q (t : Plan.Mach Tape), q < T → G q t.core → ∀ k, t.Done k → S.Clean t k →
      ∃ q', (q' ≤ q + 1 ∨ (q' ≤ q + 2 ∧ t.Clears k)) ∧ G q' (Plan.enterCore (Plan.Mach.run k t).core)) :
    S.Bound (32 + T + 1) := Main.timed_of hyps Boot.boot S G T h1 h2 h3

end Smb.Hardware
