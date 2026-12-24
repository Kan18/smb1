import Smb.Exec.Play.Step

/-!
# Executing the step (library `SmbExec`, compiled): stage-by-stage materialization

Definitions only. `Ram := UInt16 → UInt8`, so a composition of `Ram → Ram` functions re-reads the previous stage
cell by cell and the cost multiplies along `ctrlPart`. Here every stage's output is written once into a 2 KiB
`ByteArray` by a function whose result type is `ByteArray` (not `Ram`, which the compiler eta-expands, so a `let`
inside it is recomputed per cell: why `Smb.Sim.ExecProbe.memo` did not share its array).
-/
namespace Smb.Exec.Game
open Smb.Model.Play Smb.Sim

/-- A `ByteArray` as RAM (cells mirrored below `$800`). -/
@[inline] def toFn (b : ByteArray) : Ram := fun i => b.get! (i &&& 0x7FF).toNat

/-- A RAM's cells `$000-$7FF`, each read once. -/
@[noinline] def mat (f : Ram) : ByteArray := ⟨Array.ofFn (n := 0x800) fun i => f i.val.toUInt16⟩

/-- Apply a stage to a materialized RAM and materialize its output. -/
@[noinline] def stageB (f : Ram → Ram) (b : ByteArray) : ByteArray := mat (f (toFn b))

/-- Write `v c` at each cell `c` of `cs` (the cells a function writes), the rest of `b` unchanged. -/
def writeCells (b : ByteArray) (cs : List UInt16) (v : UInt16 → UInt8) : ByteArray :=
  cs.foldl (fun b c => b.set! c.toNat (v c)) b

/-- **`bgc`'s wrapper** (`Fns0.full`'s `bgc` field: `bgcApply` on the covered paths, else the open `G`): `bgcOk`
decided once, and on the covered paths only `bgcW`'s ten cells written. -/
def bgcB (G : Ram → Ram) (b : ByteArray) : ByteArray :=
  let r := toFn b
  if Smb.Exec.Play.bgcOk r then writeCells b Smb.Exec.Play.bgcW (Smb.Exec.Play.bgcRaw r) else stageB G b

/-- A function that writes only the cells `cs`: run once per written cell. Equal to `stageB f` when `f r i = r i`
off `cs` (the bridge lemma's hypothesis). -/
def writesB (f : Ram → Ram) (cs : List UInt16) (b : ByteArray) : ByteArray := writeCells b cs (f (toFn b))

/-- `msPreApply`'s cells: `crouchApply`, `jumpApply`, `xPhysApply`. -/
def msPreW : List UInt16 :=
  [0x714, 0x782, 0x416, 0x433, 0x707, 0x708, 0x1D, 0x706, 0x709, 0x70A, 0x9F, 0xFF, 0x450, 0x456, 0x702, 0x701, 0x783]

/-- On the ground (`onGroundApply` after `$789 := $18`): `$789`, `animApply`, `$33`, `fricApply`, `mphApply`, `$6FF`. -/
def groundW : List UInt16 := [0x789, 0x70C, 0x703, 0x57, 0x705, 0x45, 0x33, 0x700, 0x400, 0x86, 0x6D, 0x6FF]

/-- In the air (`jumpSwimApply`/`fallingApply` after `$789 := $18`): `$789`, `$709`, `fricApply`, `mphApply`,
`$6FF`, `gravApply`. -/
def airW : List UInt16 := [0x789, 0x709, 0x705, 0x57, 0x700, 0x400, 0x86, 0x6D, 0x6FF, 0x416, 0xCE, 0xB5, 0x433, 0x9F]

/-- `Fns0.full G`'s `msPre`, wrapped. -/
def msPreB (G : Fns0) (b : ByteArray) : ByteArray :=
  if (toFn b) 0x1D = 3 then stageB G.msPre b else writesB msPreApply msPreW b

/-- `movePart (Fns0.full G)`, wrapped: the branch decided once. -/
def movePartFullB (G : Fns0) (b : ByteArray) : ByteArray :=
  let r := toFn b
  let s := r.set 0x789 0x18
  if r 0x70B ≠ 0 then stageB G.noMove b
  else if r 0x1D = 0 then writesB (fun r => onGroundApply (r.set 0x789 0x18)) groundW b
  else if r 0x1D = 1 then
    (if s 0x70E = 0 ∧ s 0x9F + 0x40 < 0x80 ∧ s 0x704 = 0 then
      writesB (fun r => Smb.Exec.Play.jumpSwimApply (r.set 0x789 0x18)) airW b
    else stageB (fun r => G.jumpSwim (r.set 0x789 0x18)) b)
  else if r 0x1D = 2 then
    (if s 0x70E = 0 ∧ s 0x9F + 0x40 < 0x80 then
      writesB (fun r => Smb.Exec.Play.fallingApply (r.set 0x789 0x18)) airW b
    else stageB (fun r => G.falling (r.set 0x789 0x18)) b)
  else stageB G.climb b

/-- `ctrlPart (Fns0.full G)` with the three wrappers. -/
def ctrlPartFullB (G : Fns0) (b : ByteArray) : ByteArray :=
  let F := G.full
  let b := stageB F.ctrlIn b
  let b := msPreB G b
  let b := movePartFullB G b
  let b := stageB F.ctrl2 b
  let b := stageB F.scroll b
  let b := stageB F.offs b
  let b := stageB F.rel b
  let b := bgcB G.bgc b
  stageB F.hole b

/-- `PlayerMovementSubs`' dispatch, materialized. -/
def movePartB (F : Fns) (b : ByteArray) : ByteArray := stageB (movePart F) b

/-- `ctrlPart`, one stage at a time; `bgc` is `bgc` (a wrapper, or `stageB F.bgc`). -/
def ctrlPartW (F : Fns) (bgc : ByteArray → ByteArray) (b : ByteArray) : ByteArray :=
  let b := stageB F.ctrlIn b
  let b := stageB F.msPre b
  let b := movePartB F b
  let b := stageB F.ctrl2 b
  let b := stageB F.scroll b
  let b := stageB F.offs b
  let b := stageB F.rel b
  let b := bgc b
  stageB F.hole b

/-- `ctrlPart`, one stage at a time. -/
def ctrlPartB (F : Fns) (b : ByteArray) : ByteArray :=
  let b := stageB F.ctrlIn b
  let b := stageB F.msPre b
  let b := movePartB F b
  let b := stageB F.ctrl2 b
  let b := stageB F.scroll b
  let b := stageB F.offs b
  let b := stageB F.rel b
  let b := stageB F.bgc b
  stageB F.hole b

/-- The deterministic path of one in-play step through routine 8 and the engine (the outcome-set parts taken as
the identity): pause, timers, core, `ctrlPart`, `enginePre`, `enginePost`. -/
def detStepW (F : Fns) (bgc : ByteArray → ByteArray) (j₁ j₂ : UInt8) (b : ByteArray) : ByteArray :=
  let b := (b.set! 0x6FC j₁).set! 0x6FD j₂
  let b := stageB F.pause b
  let b := stageB F.timers b
  let b := stageB F.core b
  let b := ctrlPartW F bgc b
  let b := stageB F.offs b
  let b := stageB F.rel b
  let b := stageB F.gfx b
  let b := stageB F.flag b
  let b := stageB F.gameTimer b
  let b := stageB F.star b
  stageB F.engEnd b

/-- The deterministic path of one in-play step (routine 8; the outcome-set parts as the identity) over
`Fns0.full G`, with the wrappers. -/
def detStepFullB (G : Fns0) (j₁ j₂ : UInt8) (b : ByteArray) : ByteArray :=
  let F := G.full
  let b := (b.set! 0x6FC j₁).set! 0x6FD j₂
  let b := stageB F.pause b
  let b := stageB F.timers b
  let b := stageB F.core b
  let b := ctrlPartFullB G b
  let b := stageB F.offs b
  let b := stageB F.rel b
  let b := stageB F.gfx b
  let b := stageB F.flag b
  let b := stageB F.gameTimer b
  let b := stageB F.star b
  stageB F.engEnd b

def detStepB (F : Fns) (j₁ j₂ : UInt8) (b : ByteArray) : ByteArray :=
  let b := (b.set! 0x6FC j₁).set! 0x6FD j₂
  let b := stageB F.pause b
  let b := stageB F.timers b
  let b := stageB F.core b
  let b := ctrlPartB F b
  let b := stageB F.offs b
  let b := stageB F.rel b
  let b := stageB F.gfx b
  let b := stageB F.flag b
  let b := stageB F.gameTimer b
  let b := stageB F.star b
  stageB F.engEnd b

end Smb.Exec.Game
