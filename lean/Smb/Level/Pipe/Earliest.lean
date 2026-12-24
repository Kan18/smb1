import Smb.Level.Pipe.Starts
import Smb.Level.Pipe.Launch31
import Smb.Level.Pipe.GameOver
import Smb.Bound.SweepMenu530
import Smb.Level.FromBoot

/-!
# The first entry into the bonus pipe

The legs of `Pipe.Earliest`, joined. The nodes are: before control (`Seed`), control at the earliest charge (`Fast`), any other
control at the start of 1-1, a death, and the end of a game.
-/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Bound.Sweep (Aligned Landing Restart withCoins)
open Smb.Bound.Opening33 (X readX)

/-- A class whose states are reached by a handler run may be asked for more that every such run gives. -/
theorem _root_.Smb.Level.Leg.gain {S : Spec} {T : Nat} {A E : Cls} {P : Plan.Core → Prop} (h : Leg S T A E)
    (hp : ∀ q c n c', Safe S c → Tick S c n c' → E (q + n) c' → P c') : Leg S T A fun q c => E q c ∧ P c := by
  intro q₀ c₀ ha q c path hq hn
  have key : (Until S E q₀ c₀ q c ∧ (E q c → q = q₀ ∨ P c)) := by
    induction path with
    | start => exact ⟨.start, fun _ => .inl rfl⟩
    | @tick q n c c' p hne ht ih =>
      obtain ⟨u, a⟩ := ih (by omega) hne
      have ne : q = q₀ ∨ ¬ E q c := hne.elim .inl fun ne => (Classical.em (E q c)).elim (fun e => (a e).elim .inl fun pc => absurd ⟨e, pc⟩ ne) .inr
      exact ⟨.tick u ne ht, fun e => .inr (hp q c n c' (h q₀ c₀ ha q c u (by omega) ne) ht e)⟩
  refine h q₀ c₀ ha q c key.1 hq (hn.elim .inl fun ne => ?_)
  exact (Classical.em (E q c)).elim (fun e => (key.2 e).elim .inl fun pc => absurd ⟨e, pc⟩ ne) .inr

/-- The 31 frames from the earliest control leave him slow enough for 367. -/
theorem Out31.stage {c : Plan.Core} (h : Out31 c) (al : Aligned c) : Stage Free 31 c := by
  have pos := h.way.position
  have g : Smb.Bound.Opening33.gain 28 12 = 9632 := by decide
  rw [g] at pos
  have stale : Play.stale c.p.ram := blank_stale h.entry.ram.mem
  refine ⟨by rw [h.engine]; decide, .inl ⟨⟨h.entry, al, .inr (.inr ⟨⟨h.steer.firm, stale⟩, .inr (.inr ⟨h.engine, fun _ _ => ?_, h.time, h.steer.size, h.cloud⟩)⟩),
    ⟨h.load.1, Nat.le_trans h.load.2 (by decide)⟩, h.lead, Nat.zero_le _, by rw [h.screen]; omega⟩, h.short⟩⟩
  constructor <;> omega

/-- An end that is met may be replaced by another that holds on every path to it. -/
theorem _root_.Smb.Level.Leg.exits {S : Spec} {T : Nat} {A E E' : Cls} (h : Leg S T A E)
    (key : ∀ q₀ c₀, A q₀ c₀ → ∀ q c, Until S E' q₀ c₀ q c → E q c → E' q c) : Leg S T A E' := by
  intro q₀ c₀ ha q c path hq hn
  have lift : ∀ {q c}, Until S E' q₀ c₀ q c → Until S E q₀ c₀ q c := by
    intro q c path
    induction path with
    | start => exact .start
    | tick p hne ht ih => exact .tick ih (hne.imp id fun ne e => ne (key _ _ ha _ _ p e)) ht
  exact h q₀ c₀ ha q c (lift path) hq (hn.imp id fun ne e => ne (key _ _ ha _ _ path e))

/-! ## The legs -/

theorem Fell.dying {n : Nat} {c : Plan.Core} (h : Fell n c) (hn : n ≤ 367) : Dying c := by
  refine ⟨h.entry, h.engine, UInt8.le_iff_toNat_le.2 ?_⟩
  have := h.screen
  unfold Scroll.screen at this
  show (c.p.ram 0x71A).toNat ≤ 4
  omega

/-- The nodes: the first handler run, control at the earliest charge and 31 frames on, any other start of play, a death, the
loss of a life, the end of a game. -/
inductive Node | boot | fast | slow | start | dead | load | over

def nodes : Node → Cls
  | .boot => fun q c => q = 0 ∧ Boot.Start c
  | .fast => Fast
  | .slow => fun q c => q = 163 + 31 ∧ Stage Free 31 c
  | .start => fun q c => 164 ≤ q ∧ Stage Pace366 0 c
  | .dead => fun q c => 163 ≤ q ∧ Dying c
  | .load => fun q c => 164 ≤ q ∧ Reloading c
  | .over => fun q c => 164 ≤ q ∧ Ending c

/-- Some node. -/
def Met : Cls := fun q c => ∃ i, nodes i q c

theorem boot_leg : Leg pipeSpec 530 (nodes .boot) Met := by
  refine ((Smb.Bound.Sweep.Late.before_first530 pipeSpec fun _ h => h).mono (fun q c h => by
    obtain ⟨rfl, h⟩ := h; exact Smb.Bound.Sweep.boot_seed h) fun _ _ _ h => h).exits fun q₀ c₀ h0 q c path ⟨lo, l⟩ => ?_
  obtain ⟨rfl, b⟩ := h0
  rcases Nat.lt_or_eq_of_le lo with lt | rfl
  · exact ⟨.start, lt, Going.stage (Landing.going l) (by decide)⟩
  · exact ⟨.fast, fast_start b path (Nat.le_refl _) l.controls⟩

theorem fast_leg : Leg pipeSpec 530 (nodes .fast) Met := by
  refine ((launch31 530).gain (P := Aligned) fun q c n c' safe t h => h.2.entry.aligned safe t (flags_a5 blank_flags h.2.entry.ram.mem)).mono
    (fun _ _ h => h) fun q c _ h => ⟨.slow, h.1.1, h.1.2.stage h.2⟩

theorem slow_leg (K1 : blank.Checks blankKit) (K2 : cap.Checks capKit) : Leg pipeSpec 530 (nodes .slow) Met :=
  ((through K1 K2 runner367 (by decide)).shift 163).mono (fun q c ⟨h, s⟩ => ⟨by omega, by rw [h]; exact s⟩) fun q c hq ⟨lo, f⟩ =>
    ⟨.dead, lo, f.dying (by omega)⟩

theorem start_leg (K1 : blank.Checks blankKit) (K2 : cap.Checks capKit) : Leg pipeSpec 530 (nodes .start) Met :=
  (Smb.Bound.Sweep.wait_from_zero ((through K1 K2 runner366 (by decide)).mono (A' := fun k c => k = 0 ∧ Stage Pace366 0 c)
    (fun q c ⟨h, s⟩ => h ▸ s) fun _ _ _ h => h) 164).mono (fun _ _ h => h) fun q c hq ⟨start, lo, hi, f⟩ =>
      ⟨.dead, by omega, f.dying (by omega)⟩

theorem dead_leg : Leg pipeSpec 530 (nodes .dead) Met :=
  (dying 530 163).mono (fun _ _ h => h) fun q c _ h => by
    rcases h with ⟨lo, h⟩ | ⟨lo, h⟩
    · exact ⟨.start, by omega, Going.stage (Restart.going h) (by decide)⟩
    · exact ⟨.over, by omega, h⟩

theorem load_leg : Leg pipeSpec 530 (nodes .load) Met :=
  (reload 530 164).mono (fun _ _ h => h) fun q c _ h => ⟨.start, by omega, Going.stage (Restart.going h.2) (by decide)⟩

/-- The end of a game: control comes back only as after a death. -/
theorem over_leg : Leg pipeSpec 530 (fun q c => 164 ≤ q ∧ Ending c) fun q c => 164 ≤ q ∧ Restart c := ending_of (by native_decide)

theorem nodes_start (c : Plan.Core) (h : Boot.Start c) : ∃ i, nodes i 0 c := ⟨.boot, rfl, h⟩

theorem nodes_leg (K1 : blank.Checks blankKit) (K2 : cap.Checks capKit) (i : Node) : Leg pipeSpec 530 (nodes i) Met := by
  cases i with
  | boot => exact boot_leg
  | fast => exact fast_leg
  | slow => exact slow_leg K1 K2
  | start => exact start_leg K1 K2
  | dead => exact dead_leg
  | load => exact load_leg
  | over =>
    exact Leg.mono over_leg (fun _ _ h => h) fun q c _ h => ⟨.start, h.1, Going.stage (Restart.going h.2) (by decide)⟩

/-- **The earliest entry into the bonus pipe**, from the checks of the two areas. -/
theorem earliest_of (K1 : blank.Checks blankKit) (K2 : cap.Checks capKit) : Earliest :=
  bound_of_graph pipeSpec 530 nodes nodes_start (nodes_leg K1 K2)

/-- **In any graph of 1-1**: he goes into the pipe at charge 531 or later, if the state is met on a path from boot. -/
theorem entry_late (K1 : blank.Checks blankKit) (K2 : cap.Checks capKit) {q : Nat} {c : Plan.Core} (h : FromBoot oneOne q c)
    (m : c.p.ram 0x770 = 1 ∧ c.p.ram 0x772 = 3 ∧ c.p.ram 0x75F = 0 ∧ c.p.ram 0x75C = 0) (e3 : c.p.ram 0x0E = 3) : 531 ≤ q := by
  refine graph_late nodes_start (nodes_leg K1 K2) (fun c b => ?_) (FromBoot.same (S := oneOne) (S' := pipeSpec) rfl h) ?_
  · exact pipeSpec.out_mode _ ((b.2.2.2.2 0x770 (by decide) (by decide)).trans (by decide))
  · simp [pipeSpec, pipeRam, m.1, m.2.1, m.2.2.1, m.2.2.2, e3]

#print axioms earliest_of
#print axioms entry_late
end Smb.Level.Pipe
