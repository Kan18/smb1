import Smb.Plan.Interface

/-!
# The acceptance theorem from the three statements

`cpuCleanBound_of` is the whole top-level argument. Given the NES-side statement, the ROM-side
statement and the game-side bound of `N` frames, no clean run of fewer than `32 + N + 1` frames
leaves 1-1 or trips a CPU-side guard.

The arithmetic: the first handler run is entered in frame 32 or later, the runs before the
leaving one charge at least `N` frames between them, and the exit is first seen at the frame
boundary after the leaving run is entered. For World 1-1, `N` is 1,910.
-/
namespace Smb.Plan
open Smb.Goal

theorem cpuCleanBound_of (M : Model) (Start : Core → Prop) (Reg : RunPred) (N : Nat)
    (hw : Hardware Start Reg) (sim : Simulates M Reg)
    (start : ∀ c, Start c → M.Ok c ∧ M.Init (M.view c))
    (bound : Bound M N) : CpuCleanBound (32 + N + 1) := by
  intro inputs hlen hclean
  rcases hw M.Ok (fun c h => (start c h).1)
      (fun δ _ t ok k hin hcl => ⟨(sim δ t ok k hin hcl).1, (sim δ t ok k hin hcl).2.1⟩)
      (fun δ _ t ok k hd hcl hnl => ((sim δ t ok k hd.1 hcl).2.2.2 hd.2 hnl).1)
      inputs hclean with h | hL
  · exact h
  · exfalso
    obtain ⟨L⟩ := hL
    -- Every entry state of the chain is accepted, and the model has a path to it that charges
    -- no more frames than have passed.
    have key : ∀ i, i ≤ L.N → M.Ok (L.t i).core ∧
        ∃ n, Path M (M.view (L.t 0).core) n (M.view (L.t i).core) ∧ L.f 0 + n ≤ L.f i := by
      intro i
      induction i with
      | zero => intro _; exact ⟨(start _ L.start).1, 0, Path.nil _, Nat.le_refl _⟩
      | succ i ih =>
        intro hi
        obtain ⟨ok, n, path, hn⟩ := ih (by omega)
        obtain ⟨hd, hcl, hnl, hcore, h1, h2⟩ := L.link i (by omega)
        obtain ⟨ok', b, c, hstep, hc⟩ := (sim L.δ (L.t i) ok (L.k i) hd.1 hcl).2.2.2 hd.2 hnl
        rw [hcore]
        refine ⟨ok', n + c, Path.snoc path hstep, ?_⟩
        rcases hc with hc | ⟨hc, hclr⟩
        · omega
        · have := h2 hclr
          omega
    obtain ⟨ok, n, path, hn⟩ := key L.N (Nat.le_refl _)
    obtain ⟨hin, hcl, hleft⟩ := L.last
    obtain ⟨b, hexit⟩ := (sim L.δ (L.t L.N) ok (L.k L.N) hin hcl).2.2.1 hleft
    have hb := bound _ _ _ _ (start _ L.start).2 path hexit
    have := L.boot
    have := L.seen
    omega

/-- World 1-1: a game-side bound of 1,910 frames gives the acceptance theorem. -/
theorem cpuCleanBound_1943 (M : Model) (Start : Core → Prop) (Reg : RunPred)
    (hw : Hardware Start Reg) (sim : Simulates M Reg)
    (start : ∀ c, Start c → M.Ok c ∧ M.Init (M.view c))
    (bound : Bound M 1910) : CpuCleanBound 1943 :=
  cpuCleanBound_of M Start Reg 1910 hw sim start bound

end Smb.Plan
