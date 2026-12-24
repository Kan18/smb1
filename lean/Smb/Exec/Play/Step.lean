import Smb.Exec.Play.Copies
import Smb.Exec.Play.Ctrl
import Smb.Exec.Play.Pause
import Smb.Exec.Play.Timers
import Smb.Exec.Play.GameTimer
import Smb.Exec.Play.Gfx

/-!
# The model's step (library `SmbExec`, compiled), namespace `Smb.Sim`

Moved here without change from the proof modules named in each section: the proved segment functions, the
dispatch conditions, `Fns`/`FnsO`, the composition (`playStep`), and `Fns0`/`Fns0O` with their `full` models. The
proof modules import this one; the names are the same. `Fns0.full` refers to the restated copies of
`Smb.Exec.Play` (`scrollApply`, `bgcApply`, `bgcOk`, `jumpSwimApply`, `fallingApply`) and `loopOuts` to the
restated `withPair`/`pairOf`; `Smb.Sim.ExecEq` proves them equal to the originals.
-/
namespace Smb.Sim
open Smb.Model.Play Smb.Exec.Play

/-! ### From `Smb.Sim.CoreSeg` -/

/-- **The model of the prefix**: player `$753`'s joypad bits to `$6FC`, and the caller's frame `$1FA`/`$1FB`. -/
def coreApply (r : Ram) : Ram := fun i =>
  bif i == 0x6FC then (bif r 0x753 == 1 then r 0x6FD else r 0x6FC)
  else bif i == 0x1FA then 0x77 else bif i == 0x1FB then 0x81 else r i

/-! ### From `Smb.Sim.MsPreSeg` -/

def msPreApply (r : Ram) : Ram := physicsApply (crouchApply r)

/-! ### From `Smb.Sim.PauseSeg` -/

/-- The segment's RAM effect: `pauseApply`, and the return address `$80EC` at `$1FB`/`$1FC`. -/
def pauseSt (ram : Ram) : Ram :=
  fun i => bif i == 0x1FB then 0xEC else bif i == 0x1FC then 0x80 else pauseApply ram i

/-! ### From `Smb.Sim.RomLeafDone` -/

/-- The timer does not tick: not in game mode, Mario not in his normal states (`$0E` < 8 or = `$0B`), below the
screen (`$B5` ≥ 2), or the frame counter `$787` still running. -/
def gtIdle (r : Ram) : Prop := r 0x770 = 0 ∨ r 0x0E < 8 ∨ r 0x0E = 0x0B ∨ 2 ≤ r 0xB5 ∨ r 0x787 ≠ 0

instance (r : Ram) : Decidable (gtIdle r) := by unfold gtIdle; infer_instance

/-! ### From `Smb.Sim.AirSeg` -/

def preJS (x : Ram) : Prop := x 0x70E = 0 ∧ x 0x9F + 0x40 < 0x80 ∧ x 0x704 = 0

def preFA (x : Ram) : Prop := x 0x70E = 0 ∧ x 0x9F + 0x40 < 0x80

/-! ### From `Smb.Sim.EngIdleSeg` -/

/-- **The idle row's condition** (model cells `$71F`, `$73D`). -/
def engIdle (r : Ram) : Bool := r 0x71F == 0 && ((r 0x73D - 0x20) &&& 0x80 != 0)

/-- **The idle row's model.** -/
def engIdleApply (r : Ram) : Ram := fun i => bif i == 0x0D then r 0x0A else bif i == 0x0C then 0 else r i

/-! ### From `Smb.Sim.RunPlay` -/

/-- The model functions of the segments not yet proved. -/
structure Fns where
  pause : Ram → Ram
  timers : Ram → Ram
  core : Ram → Ram
  ctrlIn : Ram → Ram
  msPre : Ram → Ram
  noMove : Ram → Ram
  climb : Ram → Ram
  jumpSwim : Ram → Ram
  falling : Ram → Ram
  ctrl2 : Ram → Ram
  scroll : Ram → Ram
  offs : Ram → Ram
  rel : Ram → Ram
  bgc : Ram → Ram
  hole : Ram → Ram
  engSkip : Ram → Ram
  gfx : Ram → Ram
  flag : Ram → Ram
  gameTimer : Ram → Ram
  star : Ram → Ram
  engEnd : Ram → Ram

def paused (r : Ram) : Bool := r 0x776 &&& 1 != 0

/-- Mode 1, task 3: `GameCoreRoutine` runs and dispatches on `GameEngineSubroutine` (`$0E`). -/
def inPlay (r : Ram) : Bool := r 0x770 == 1 && r 0x772 == 3

/-- `PlayerMovementSubs` after `PlayerPhysicsSub`: the dispatch on `Player_State`. -/
def movePart (F : Fns) (r : Ram) : Ram :=
  if r 0x70B ≠ 0 then F.noMove r
  else if r 0x1D = 0 then onGroundApply (r.set 0x789 0x18)
  else if r 0x1D = 1 then F.jumpSwim (r.set 0x789 0x18)
  else if r 0x1D = 2 then F.falling (r.set 0x789 0x18)
  else F.climb r

/-- `PlayerCtrlRoutine`. -/
def ctrlPart (F : Fns) (r : Ram) : Ram :=
  F.hole (F.bgc (F.rel (F.offs (F.scroll (F.ctrl2 (movePart F (F.msPre (F.ctrlIn r))))))))

/-- `GameEngine` after the enemy loop, up to `BlockObjectsCore` (`$AF10` → `$AF1C`). -/
def enginePre (F : Fns) (r : Ram) : Ram := F.gfx (F.rel (F.offs r))

/-- `GameEngine` after the block objects (`$AF29` → `$AF92`). -/
def enginePost (F : Fns) (r : Ram) : Ram := F.engEnd (F.star (F.gameTimer (F.flag r)))

/-- The parts with outcome sets, around the deterministic `Fns`. -/
structure FnsO (E : Type) where
  d : Fns
  other : E → Ram → List (Ram × E)
  /-- `GameRoutines` entry `k` (`$0E` = k ≠ 8, k ≤ 12), dispatch included: `$B04A` → `$AEF6`. -/
  rout : UInt8 → E → Ram → List (Ram × E)
  enemies : E → Ram → List (Ram × E)
  blockObj : E → Ram → List (Ram × E)

/-- `GameEngine` from `$AF01`: the enemy loop's outcomes, then the block objects'. -/
def engineOut {E : Type} (F : FnsO E) (e : E) (r : Ram) : List (Ram × E) :=
  (F.enemies e r).flatMap fun o => (F.blockObj o.2 (enginePre F.d o.1)).flatMap fun o' => [(enginePost F.d o'.1, o'.2)]

/-- `GameRoutines` from `$B04A`: entry 8 is `PlayerCtrlRoutine` (`ctrlPart`); the others are `F.rout`. -/
def routOut {E : Type} (F : FnsO E) (e : E) (r : Ram) : List (Ram × E) :=
  if r 0x0E = 8 then [(ctrlPart F.d r, e)] else F.rout (r 0x0E) e r

/-- `GameEngine` or its skip, from `$AEF6`: **the engine tail, shared by every routine**. -/
def tailEng {E : Type} (F : FnsO E) (o : Ram × E) : List (Ram × E) :=
  if 3 ≤ o.1 0x772 then engineOut F o.2 o.1 else [(F.d.engSkip o.1, o.2)]

/-- `GameCoreRoutine` from the in-play prefix: the routine for `$0E`, then the engine tail. -/
def coreOut {E : Type} (F : FnsO E) (e : E) (r : Ram) : List (Ram × E) :=
  (routOut F e (F.d.core r)).flatMap (tailEng F)

def tailOut {E : Type} (F : FnsO E) (e : E) (r : Ram) : List (Ram × E) :=
  if paused r then [(r, e)] else if inPlay r then coreOut F e r else F.other e r

/-- **The model's step for one handler run**, at the joypad pair `j₁ j₂`: its outcomes. -/
def playStep {E : Type} (F : FnsO E) (j₁ j₂ : UInt8) (e : E) (r : Ram) : List (Ram × E) :=
  tailOut F e (F.d.timers (F.d.pause ((r.set 0x6FC j₁).set 0x6FD j₂)))

/-! ### From `Smb.Sim.EnemyLoopRun` -/

/-- The empty loop's outcomes on the model: the entry RAM, or it with the area's cursor-0 pair. -/
def loopOuts {E : Type} (e : E) (r : Ram) : List (Ram × E) := [(r, e), (withPair r (pairOf r), e)]

/-! ### From `Smb.Sim.HandlerRun` -/

/-- The model functions of the open segments. -/
structure Fns0 where
  msPre : Ram → Ram
  noMove : Ram → Ram
  climb : Ram → Ram
  jumpSwim : Ram → Ram
  falling : Ram → Ram
  bgc : Ram → Ram
  hole : Ram → Ram
  flag : Ram → Ram
  gameTimer : Ram → Ram
  engEnd : Ram → Ram

/-- The full model: proved functions where proved. -/
def Fns0.full (G : Fns0) : Fns :=
  { pause := pauseSt, timers := timersApply, core := coreApply, ctrlIn := ctrlInApply,
    msPre := fun r => if r 0x1D = 3 then G.msPre r else msPreApply r, noMove := G.noMove, climb := G.climb, jumpSwim := fun r => if r 0x70E = 0 ∧ r 0x9F + 0x40 < 0x80 ∧ r 0x704 = 0 then jumpSwimApply r else G.jumpSwim r,
    falling := fun r => if r 0x70E = 0 ∧ r 0x9F + 0x40 < 0x80 then fallingApply r else G.falling r,
    ctrl2 := ctrl2Apply, scroll := scrollApply, offs := id, rel := relApply, bgc := fun r => if bgcOk r = true then bgcApply r else G.bgc r,
    hole := fun r => if holeNear r then holeApply r else G.hole r,
    engSkip := id, gfx := gfxApply,
    flag := fun r => if flagHere r = true then
      (if (flagSliding r && flagDone r && !flagOk r) = true then G.flag r else flagApply r) else r,
    gameTimer := fun r => if gtIdle r then r else if clockZero r then G.gameTimer r else gameTimerApply r, star := id,
    engEnd := fun r => if engIdle r = true then engIdleApply r else G.engEnd r }

/-- The open parts with outcome sets, around `Fns0`. -/
structure Fns0O (E : Type) where
  d : Fns0
  other : E → Ram → List (Ram × E)
  rout : UInt8 → E → Ram → List (Ram × E)
  /-- The enemy loop off the empty-loop row (`¬ spec_enemyLoop.P` at `$AF01`). -/
  enemies : E → Ram → List (Ram × E)
  /-- The empty loop's continuation from `$C1D5` (a load) to `$AF10`. -/
  load : E → Ram → List (Ram × E)

/-- The full model with outcome sets: the block objects are proved (one outcome, no change on the model cells). -/
def Fns0O.full {E : Type} (G : Fns0O E) : FnsO E :=
  { d := G.d.full, other := G.other, rout := G.rout, enemies := fun e r => loopOuts e r ++ G.load e r ++ G.enemies e r, blockObj := fun e r => [(r, e)] }

/-! ### The wide step

The four changes (`Exec/Game/Step.lean`: `ctrlE` at `bgc`'s input, `blockMT` and `flag` as outcome slots,
`engEndE` at `engEnd`'s input) and the six leaves whose entry condition is not an invariant, as case splits on the
RAM at their own site: `fireball` (`$AEFE`, an outcome slot), `gfx` (`$AF16`), `blockMT` (`$AF19`), `blockObj`
(`$AF1C`), `misc` (`$AF29`) and `star` (`$AF3B`). `FnsO`/`playStep` are kept as they are.

A case split in the model may read only model cells (`Mcell`) or `E`.
* `fireball` and `star` split on the site's RAM (`$756`, `$79F`: model cells).
* `blockMT` and `blockObj` split on tests on `E` (`Fns0W.blockMTT`/`blockObjT`): `$3EC`/`$3ED`/`$26`/`$27` are
  not model cells.
* `gfx` and `misc` are not split in the model. Their wide machine paths have the narrow outcome on model cells:
  `d.gfx r` and `r`. The split is on the machine, in the proof.
-/

/-- The parts of the wide step. -/
structure FnsW (E : Type) where
  d : Fns
  other : E → Ram → List (Ram × E)
  rout : UInt8 → E → Ram → List (Ram × E)
  enemies : E → Ram → List (Ram × E)
  /-- `$AEFE` → `$AF01` (`FireballObjCore` …). -/
  fireball : E → Ram → List (Ram × E)
  /-- `BlockObjMT_Updater` (`$AF19` → `$AF1C`). -/
  blockMT : E → Ram → List (Ram × E)
  blockObj : E → Ram → List (Ram × E)
  /-- `FlagpoleRoutine` (`$AF32` → `$AF35`). -/
  flag : E → Ram → List (Ram × E)
  /-- The head hit's effect on `E`, from the input of `d.bgc`. -/
  ctrlE : E → Ram → E
  /-- The area parser's effect on `E`, from the input of `d.engEnd`. -/
  engEndE : E → Ram → E

/-- `PlayerCtrlRoutine` up to the background collision. -/
def ctrlPreW (F : Fns) (r : Ram) : Ram :=
  F.rel (F.offs (F.scroll (F.ctrl2 (movePart F (F.msPre (F.ctrlIn r))))))

/-- `GameEngine` from `$AF01`: enemies, `offs`/`rel`/`gfx`, `blockMT`, `blockObj`, then `misc`, cannons and whirl
(the identity on model cells), `flag`, `gameTimer`/`star`, `engEnd`. -/
def engineOutW {E : Type} (F : FnsW E) (e : E) (r : Ram) : List (Ram × E) :=
  (F.enemies e r).flatMap fun o =>
    (F.blockMT o.2 (F.d.gfx (F.d.rel (F.d.offs o.1)))).flatMap fun m =>
      (F.blockObj m.2 m.1).flatMap fun b =>
        (F.flag b.2 b.1).flatMap fun f =>
          let p := F.d.star (F.d.gameTimer f.1)
          [(F.d.engEnd p, F.engEndE f.2 p)]

def routOutW {E : Type} (F : FnsW E) (e : E) (r : Ram) : List (Ram × E) :=
  if r 0x0E = 8 then
    let p := ctrlPreW F.d r
    [(F.d.hole (F.d.bgc p), F.ctrlE e p)]
  else F.rout (r 0x0E) e r

/-- The engine tail: `fireball` at `$AEFE`, then the engine. -/
def tailEngW {E : Type} (F : FnsW E) (o : Ram × E) : List (Ram × E) :=
  if 3 ≤ o.1 0x772 then (F.fireball o.2 o.1).flatMap fun q => engineOutW F q.2 q.1
  else [(F.d.engSkip o.1, o.2)]

def coreOutW {E : Type} (F : FnsW E) (e : E) (r : Ram) : List (Ram × E) :=
  (routOutW F e (F.d.core r)).flatMap (tailEngW F)

def tailOutW {E : Type} (F : FnsW E) (e : E) (r : Ram) : List (Ram × E) :=
  if paused r then [(r, e)] else if inPlay r then coreOutW F e r else F.other e r

/-- **The wide step for one handler run**, at the joypad pair `j₁ j₂`. -/
def playStepW {E : Type} (F : FnsW E) (j₁ j₂ : UInt8) (e : E) (r : Ram) : List (Ram × E) :=
  tailOutW F e (F.d.timers (F.d.pause ((r.set 0x6FC j₁).set 0x6FD j₂)))

/-- `FnsO` as a wide instance: no fireball or misc change, `blockMT` the identity, `flag` deterministic,
trivial updaters. -/
def FnsW.ofO {E : Type} (F : FnsO E) : FnsW E :=
  { d := F.d, other := F.other, rout := F.rout, enemies := F.enemies, fireball := fun e r => [(r, e)],
    blockMT := fun e r => [(r, e)], blockObj := F.blockObj, flag := fun e r => [(F.d.flag r, e)],
    ctrlE := fun e _ => e, engEndE := fun e _ => e }

/-- The narrow conditions, each on the RAM at its own site (the entry condition minus what `Ok` gives).
`fireNarrow` and `starNarrow` read model cells and are the model's tests. `blockMTNarrow` and `blockObjNarrow` read
cells outside `Mcell`: they are the **machine** conditions that `Fns0W`'s tests on `E` must imply (`FactsW`).
`gfxNarrow` and `miscNarrow` are machine conditions for the proof's split only. -/
def fireNarrow (r : Ram) : Bool := decide (r 0x756 ≤ 1)
def gfxNarrow (r : Ram) : Bool := r 0x711 == 0
def blockMTNarrow (r : Ram) : Bool := r 0x3EC == 0 && r 0x3ED == 0
def blockObjNarrow (r : Ram) : Bool := r 0x26 == 0 && r 0x27 == 0
def miscNarrow (r : Ram) : Bool :=
  r 0x2A == 0 && r 0x2B == 0 && r 0x2C == 0 && r 0x2D == 0 && r 0x2E == 0 && r 0x2F == 0 && r 0x30 == 0 &&
    r 0x31 == 0 && r 0x32 == 0
def starNarrow (r : Ram) : Bool := r 0x79F == 0

/-- The open parts of the wide step: `Fns0O`, four wide branches, the updaters, and the two narrow
tests on `E`: `$3EC`/`$3ED` and `$26`/`$27` are not model cells, so the model's choice of branch reads `E`
(a `FactsW` link gives the machine's narrow condition from `Inv e` and the test). -/
structure Fns0W (E : Type) where
  o : Fns0O E
  fireballW : E → Ram → List (Ram × E)
  blockMTW : E → Ram → List (Ram × E)
  blockObjW : E → Ram → List (Ram × E)
  blockMTT : E → Bool
  blockObjT : E → Bool
  starW : Ram → Ram
  ctrlE : E → Ram → E
  engEndE : E → Ram → E

/-- The full wide model: each of the four is its proved leaf where its narrow test holds (fireball, star: on the
site's RAM, model cells; blockMT, blockObj: on `E`). `gfx` is `d.gfx`; `misc` is the identity. -/
def Fns0W.full {E : Type} (G : Fns0W E) : FnsW E :=
  let d := G.o.d.full
  { d := { d with star := fun r => if starNarrow r = true then d.star r else G.starW r },
    other := G.o.other, rout := G.o.rout,
    enemies := fun e r => loopOuts e r ++ G.o.load e r ++ G.o.enemies e r,
    fireball := fun e r => if fireNarrow r = true then [(r, e)] else G.fireballW e r,
    blockMT := fun e r => if G.blockMTT e = true then [(r, e)] else G.blockMTW e r,
    blockObj := fun e r => if G.blockObjT e = true then [(r, e)] else G.blockObjW e r,
    flag := fun e r => [(d.flag r, e)],
    ctrlE := G.ctrlE, engEndE := G.engEndE }

/-- The instance whose wide branches are the narrow ones (and trivial updaters): `Fns0W.full` of it is
`FnsW.ofO (Fns0O.full G)` (`Sim/StepW.lean`). -/
def Fns0W.ofO {E : Type} (G : Fns0O E) : Fns0W E :=
  { o := G, fireballW := fun e r => [(r, e)], blockMTW := fun e r => [(r, e)], blockObjW := fun e r => [(r, e)],
    blockMTT := fun _ => true, blockObjT := fun _ => true,
    starW := G.d.full.star, ctrlE := fun e _ => e, engEndE := fun e _ => e }

end Smb.Sim
