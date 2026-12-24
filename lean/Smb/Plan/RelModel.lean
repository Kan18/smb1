import Smb.Plan.Assembly

/-!
# The model read through a relation

`Model.view : Core → Game` makes the model state a function of the entry state. That is too
strong for a model with fields that are bounds or records and not RAM cells: the front of the
enemies (a position no enemy has passed), or the block a power-up was bumped from. Such a field
has many admissible values for one RAM, and it has to be carried from run to run.

`RelModel` replaces `view` with a relation `Abs c g`: the model state `g` is one of the
descriptions of the entry state `c`. `SimulatesR` is `Simulates` with the description of the
entry state given and a description of the next entry state to be found. `cpuCleanBound_of_rel`
is `cpuCleanBound_of` for it.

Nothing in `Interface.lean` changes. `Hardware` does not mention the model, so the NES-side
proof is used as it stands, with the invariant "accepted, and has a description". A `Model` is
the special case `Abs c g := g = view c` (`Model.toRel`, `simulatesR_of_simulates`).
-/
namespace Smb.Plan
open Smb.Goal

/-- A game model read through a relation. `step`, `Ok` and `Init` are as in `Model`. -/
structure RelModel where
  Game : Type
  step : Game → UInt8 → List (Outcome Game)
  /-- `g` describes the entry state `c`. -/
  Abs : Core → Game → Prop
  /-- "Memory is sane", asserted at entry states only. -/
  Ok : Core → Prop
  /-- The model states the run may start in. -/
  Init : Game → Prop

/-- **The ROM-side statement for a relational model.** As `Simulates`, for every description `g`
of the entry state: an exit shown in RAM is an exit the model allows from `g`, and a completed
run that never showed the level as left ends in an accepted entry state with a description `g'`
that the model allows as a step from `g`, at a cost the ROM really pays. -/
def SimulatesR (M : RelModel) (Reg : RunPred) : Prop :=
  ∀ (δ : Type) [Device δ] (t : Mach δ), M.Ok t.core → ∀ g, M.Abs t.core g →
    ∀ k, t.Inside k → t.Clean k →
    (Mach.run k t).p.bad = false ∧
    Reg δ t k ∧
    (leftRam (Mach.run k t).p.ram = true → ∃ b, Outcome.exit ∈ M.step g b) ∧
    ((Mach.run k t).p.regs.pc = idlePC → t.NotLeft k →
      M.Ok (enterCore (Mach.run k t).core) ∧
      ∃ g' b c, M.Abs (enterCore (Mach.run k t).core) g' ∧ Outcome.next g' c ∈ M.step g b ∧
        (c ≤ 1 ∨ (c = 2 ∧ t.Clears k)))

/-- `PathR M g n g'`: the model can go from `g` to `g'`, charging `n` frames in all. -/
inductive PathR (M : RelModel) : M.Game → Nat → M.Game → Prop where
  | nil (g : M.Game) : PathR M g 0 g
  | snoc {g g' g'' : M.Game} {n c : Nat} {b : UInt8} :
      PathR M g n g' → Outcome.next g'' c ∈ M.step g' b → PathR M g (n + c) g''

/-- **The game-side statement.** Every path from an initial state to a state that can exit has
charged at least `N` frames. -/
def BoundR (M : RelModel) (N : Nat) : Prop :=
  ∀ (g₀ g : M.Game) (n : Nat) (b : UInt8),
    M.Init g₀ → PathR M g₀ n g → Outcome.exit ∈ M.step g b → N ≤ n

/-- The acceptance theorem from the three statements, for a relational model. The start
hypothesis asks for an initial description of every state the boot proof gives. -/
theorem cpuCleanBound_of_rel (M : RelModel) (Start : Core → Prop) (Reg : RunPred) (N : Nat)
    (hw : Hardware Start Reg) (sim : SimulatesR M Reg)
    (start : ∀ c, Start c → M.Ok c ∧ ∃ g, M.Abs c g ∧ M.Init g)
    (bound : BoundR M N) : CpuCleanBound (32 + N + 1) := by
  intro inputs hlen hclean
  rcases hw (fun c => M.Ok c ∧ ∃ g, M.Abs c g)
      (fun c h => ⟨(start c h).1, (start c h).2.imp fun _ hg => hg.1⟩)
      (fun δ _ t ⟨ok, g, hg⟩ k hin hcl =>
        ⟨(sim δ t ok g hg k hin hcl).1, (sim δ t ok g hg k hin hcl).2.1⟩)
      (fun δ _ t ⟨ok, g, hg⟩ k hd hcl hnl => by
        obtain ⟨ok', g', _, _, hg', _⟩ := (sim δ t ok g hg k hd.1 hcl).2.2.2 hd.2 hnl
        exact ⟨ok', g', hg'⟩)
      inputs hclean with h | hL
  · exact h
  · exfalso
    obtain ⟨L⟩ := hL
    obtain ⟨ok₀, g₀, habs₀, hinit⟩ := start _ L.start
    -- Every entry state of the chain is accepted and has a description that the model reaches
    -- from `g₀`, charging no more frames than have passed.
    have key : ∀ i, i ≤ L.N → M.Ok (L.t i).core ∧
        ∃ g n, M.Abs (L.t i).core g ∧ PathR M g₀ n g ∧ L.f 0 + n ≤ L.f i := by
      intro i
      induction i with
      | zero => intro _; exact ⟨ok₀, g₀, 0, habs₀, PathR.nil _, Nat.le_refl _⟩
      | succ i ih =>
        intro hi
        obtain ⟨ok, g, n, habs, path, hn⟩ := ih (by omega)
        obtain ⟨hd, hcl, hnl, hcore, h1, h2⟩ := L.link i (by omega)
        obtain ⟨ok', g', b, c, habs', hstep, hc⟩ :=
          (sim L.δ (L.t i) ok g habs (L.k i) hd.1 hcl).2.2.2 hd.2 hnl
        rw [hcore]
        refine ⟨ok', g', n + c, habs', PathR.snoc path hstep, ?_⟩
        rcases hc with hc | ⟨hc, hclr⟩
        · omega
        · have := h2 hclr
          omega
    obtain ⟨ok, g, n, habs, path, hn⟩ := key L.N (Nat.le_refl _)
    obtain ⟨hin, hcl, hleft⟩ := L.last
    obtain ⟨b, hexit⟩ := (sim L.δ (L.t L.N) ok g habs (L.k L.N) hin hcl).2.2.1 hleft
    have hb := bound _ _ _ _ hinit path hexit
    have := L.boot
    have := L.seen
    omega

/-- World 1-1: a game-side bound of 1,910 frames gives the acceptance theorem. -/
theorem cpuCleanBound_1943_rel (M : RelModel) (Start : Core → Prop) (Reg : RunPred)
    (hw : Hardware Start Reg) (sim : SimulatesR M Reg)
    (start : ∀ c, Start c → M.Ok c ∧ ∃ g, M.Abs c g ∧ M.Init g)
    (bound : BoundR M 1910) : CpuCleanBound 1943 :=
  cpuCleanBound_of_rel M Start Reg 1910 hw sim start bound

/-! ## A `Model` is a relational model -/

/-- A model with a `view` as a relational model: the only description of `c` is `view c`. -/
def Model.toRel (M : Model) : RelModel where
  Game := M.Game
  step := M.step
  Abs := fun c g => g = M.view c
  Ok := M.Ok
  Init := M.Init

theorem simulatesR_of_simulates {M : Model} {Reg : RunPred} (h : Simulates M Reg) :
    SimulatesR M.toRel Reg := by
  intro δ _ t ok g hg k hin hcl
  cases hg
  obtain ⟨h1, h2, h3, h4⟩ := h δ t ok k hin hcl
  refine ⟨h1, h2, h3, fun hpc hnl => ?_⟩
  obtain ⟨ok', b, c, hstep, hc⟩ := h4 hpc hnl
  exact ⟨ok', _, b, c, rfl, hstep, hc⟩

end Smb.Plan
