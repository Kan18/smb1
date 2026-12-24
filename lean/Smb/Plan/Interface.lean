import Smb.Plan.Mach
import Smb.Plan.CpuFault

/-!
# The three statements

Everything the proof of `CpuCleanBound 1943` is split into is stated here, with nothing proved.
`Smb.Plan.Assembly` derives the acceptance theorem from these statements.

* `Simulates M Reg`: one run of the NMI handler on `Mach δ`, for every device, from a state the
  model's invariant `M.Ok` accepts. The ROM-side proof.
* `Hardware Start Reg`: an NES run is a chain of such handler runs, each entered in a known
  frame. The NES-side proof. It knows nothing about the game.
* `Bound M N`: every path of the game model that reaches an exit has charged `N` frames. The
  game-side proof. It knows nothing about the ROM.

## A handler run

A run starts at an *entry state*: the machine just after the NMI sequence, at `$8082`. It ends,
if it ends, when the program counter first reaches the idle loop at `$8057`, which is where
`RTI` returns to. `Inside t k` says the first `k` instructions from `t` are all part of the run,
so `run k t` is a state inside the run or the state it returns in.

Statements are about every such prefix, not only about completed runs. A video frame can end in
the middle of a handler run, after the level number has been stored and before the return, and a
run stuck in a wait loop never returns at all. Nothing here asks a run to terminate.

## `Reg` and `Start`

They are parameters here. The proof takes `Smb.Hardware.RegPc` and `Smb.Boot.Start` for them.

* `Reg` is whatever `Hardware` needs to know about a run beyond "no CPU-side guard trips": that
  NMIs stay disabled between the handler's first store to `$2000` and its last, that the last is
  preceded by the `$2002` read at `$8178`, and whatever the two-frame cost of an area clear needs.
  The NES side asks for it and the ROM side proves it.
* `Start` describes the first entry state at or after frame 32. `Smb.Boot.boot` proves it.

The bound of World 1-1 is put together from legs (`Smb.Level.Leg`) and not from one game model, so it uses
`Hardware` but neither `Simulates` nor `Bound`.
-/
namespace Smb.Plan
open Smb.Goal

/-! ## RAM predicates

The goal's `left` and `cleanAt`, on RAM as a function. -/

/-- `Goal.left` on a RAM function. -/
def leftRam (r : UInt16 → UInt8) : Bool := r 0x770 == 1 && (r 0x75F != 0 || r 0x75C != 0)

/-- `Goal.cleanAt` on a RAM function: the two buffer offsets are within their limits. -/
def cleanRam (r : UInt16 → UInt8) : Bool :=
  r 0x300 ≤ cleanLimit && r 0x340 ≤ (if r 0x770 == 1 && r 0x772 == 3 then cleanLimit2 else loadLimit2)

/-! ## Handler runs -/

/-- The idle loop, `EndlessLoop: jmp EndlessLoop`. The handler's `RTI` returns here. -/
def idlePC : UInt16 := 0x8057

/-- The NMI handler's first instruction. -/
def entryPC : UInt16 := 0x8082

namespace Mach
variable {δ : Type} [Device δ]

/-- The first `k` instructions from `t` are inside the handler run: none starts at the idle loop. -/
def Inside (t : Mach δ) (k : Nat) : Prop := ∀ j, j < k → (run j t).p.regs.pc ≠ idlePC

/-- The run returns after exactly `k` instructions. -/
def Done (t : Mach δ) (k : Nat) : Prop := Inside t k ∧ (run k t).p.regs.pc = idlePC

/-- The buffer offsets are within their limits at each of the first `k` instruction boundaries.
This is the no-overflow assumption restricted to one run. -/
def Clean (t : Mach δ) (k : Nat) : Prop := ∀ j, j ≤ k → cleanRam (run j t).p.ram = true

/-- RAM does not show the level as left at any of the first `k` instruction boundaries. -/
def NotLeft (t : Mach δ) (k : Nat) : Prop := ∀ j, j ≤ k → leftRam (run j t).p.ram = false

/-- Within the first `k` instructions the run enters `InitializeMemory` (`$90CC`) with `Y = $4B`,
which is how `InitializeArea` clears memory. That call alone takes 33,654 cycles, more than a
frame, so the handler misses the next vertical blank and the run costs two frames. -/
def Clears (t : Mach δ) (k : Nat) : Prop :=
  ∃ j, j ≤ k ∧ (run j t).p.regs.pc = 0x90CC ∧ (run j t).p.regs.y = 0x4B

end Mach

/-- A property of the first `k` instructions of a run, for every device. -/
abbrev RunPred := ∀ (δ : Type) [Device δ], Mach δ → Nat → Prop

/-! ## The game model -/

/-- What one step of the game model can do: go on to another state, charging a number of
frames, or leave the level. -/
inductive Outcome (γ : Type) where
  | next (g : γ) (frames : Nat)
  | exit

/-- A game model, and how it reads the machine. `step` is hand-written and may be loose: it lists
every outcome the model allows for a controller byte, and the ROM has to stay within the list. -/
structure Model where
  Game : Type
  step : Game → UInt8 → List (Outcome Game)
  /-- The model state of an entry state. -/
  view : Core → Game
  /-- "Memory is sane", asserted at entry states only. -/
  Ok : Core → Prop
  /-- The model states the run may start in. -/
  Init : Game → Prop

/-- **The ROM-side statement.** Take a handler run from an entry state the model accepts, on any
device, and any prefix of it that keeps the buffers within their limits.

1. No CPU-side guard has tripped.
2. The prefix has whatever `Hardware` needs (`Reg`).
3. If RAM shows the level as left, the model allows an exit from the entry state.
4. If the run has returned and the level was never shown as left, the next entry state is
   accepted, and the model allows the step to it. The step is charged two frames only if the run
   did the area clear, and at most one otherwise.

The controller byte `b` is whatever the run read. It is existential because the device is
arbitrary: the model has to allow the step for *some* byte, and `Bound` covers every path. -/
def Simulates (M : Model) (Reg : RunPred) : Prop :=
  ∀ (δ : Type) [Device δ] (t : Mach δ), M.Ok t.core → ∀ k, t.Inside k → t.Clean k →
    (Mach.run k t).p.bad = false ∧
    Reg δ t k ∧
    (leftRam (Mach.run k t).p.ram = true → ∃ b, Outcome.exit ∈ M.step (M.view t.core) b) ∧
    ((Mach.run k t).p.regs.pc = idlePC → t.NotLeft k →
      M.Ok (enterCore (Mach.run k t).core) ∧
      ∃ b c, Outcome.next (M.view (enterCore (Mach.run k t).core)) c ∈ M.step (M.view t.core) b ∧
        (c ≤ 1 ∨ (c = 2 ∧ t.Clears k)))

/-- `Path M g n g'`: the model can go from `g` to `g'`, charging `n` frames in all. -/
inductive Path (M : Model) : M.Game → Nat → M.Game → Prop where
  | nil (g : M.Game) : Path M g 0 g
  | snoc {g g' g'' : M.Game} {n c : Nat} {b : UInt8} :
      Path M g n g' → Outcome.next g'' c ∈ M.step g' b → Path M g (n + c) g''

/-- **The game-side statement.** Every path from an initial state to a state that can exit has
charged at least `N` frames. -/
def Bound (M : Model) (N : Nat) : Prop :=
  ∀ (g₀ g : M.Game) (n : Nat) (b : UInt8),
    M.Init g₀ → Path M g₀ n g → Outcome.exit ∈ M.step g b → N ≤ n

/-! ## The NES side -/

/-- What `Hardware` reports about a run of `frames` frames in which RAM shows the level as left
at some instruction.

Handler runs `0` to `N - 1` completed without showing it; run `N` is the one that does. Run `i`
is entered during frame `f i` (zero-based, so before the boundary `f i + 1`), from entry state
`t i`, and `k i` is how many of its instructions are meant. Each completed run costs a frame,
and two if it did the area clear.

The entry states run on a device `δ` that the NES side chooses. It cannot be `NES` itself: a
handler run that crosses a frame boundary sees a new controller byte on the real machine (the
frame loop's `startFrame`), and a `Mach NES` device changes only through bus accesses. The NES side uses a tape that replays the values its reads returned.
`Simulates` holds for every device, so the assembly does not care which one it is. -/
structure Leaving (Start : Core → Prop) (frames : Nat) where
  δ : Type
  [dev : Device δ]
  N : Nat
  t : Nat → Mach δ
  f : Nat → Nat
  k : Nat → Nat
  /-- The first entry at or after frame 32 is a state the boot proof describes. -/
  start : Start (t 0).core
  boot : 32 ≤ f 0
  link : ∀ i, i < N →
    (t i).Done (k i) ∧ (t i).Clean (k i) ∧ (t i).NotLeft (k i) ∧
    (t (i + 1)).core = enterCore (Mach.run (k i) (t i)).core ∧
    f i + 1 ≤ f (i + 1) ∧ ((t i).Clears (k i) → f i + 2 ≤ f (i + 1))
  last : (t N).Inside (k N) ∧ (t N).Clean (k N) ∧ leftRam (Mach.run (k N) (t N)).p.ram = true
  /-- The leaving run is entered in a frame of the run observed. -/
  seen : f N + 1 ≤ frames

attribute [instance] Leaving.dev

/-- **The NES-side statement.** Let `G` be any property of entry states that holds at the start,
whose runs are regular and fault-free on every clean prefix, and that holds again at the next
entry after a clean completed run that never showed the level as left. Then a clean NES run
from power-on does one of two things.

* It never shows the level as left, at a frame boundary or anywhere else, and no CPU-side guard
  trips.
* Or it is a chain of handler runs as `Leaving` describes, ending in the run that shows it.

The proof runs the NES and a `Mach` on a tape device side by side, so it needs the three
hypotheses only for that device. They are stated for every device because that is what
`Simulates` supplies. -/
def Hardware (Start : Core → Prop) (Reg : RunPred) : Prop :=
  ∀ G : Core → Prop,
    (∀ c, Start c → G c) →
    (∀ (δ : Type) [Device δ] (t : Mach δ), G t.core → ∀ k, t.Inside k → t.Clean k →
      (Mach.run k t).p.bad = false ∧ Reg δ t k) →
    (∀ (δ : Type) [Device δ] (t : Mach δ), G t.core → ∀ k, t.Done k → t.Clean k → t.NotLeft k →
      G (enterCore (Mach.run k t).core)) →
    ∀ inputs : List UInt8, NoOverflow inputs →
      (left (NES.runFrames inputs initial) = false ∧ cpuFault inputs = false) ∨
      Nonempty (Leaving Start inputs.length)

end Smb.Plan
