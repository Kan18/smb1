import Smb.Exec.Play.Step

/-!
# The game model's step (library `SmbExec`, compiled): `playStep` with three updaters

Definitions only. A copy of `Smb.Sim`'s composition (`Smb/Exec/Play/Step.lean`) with exactly four changes, below; everything else is the definition, called by name.
`Smb.Model.Game.StepEq.playStepG_eq` says that with trivial updaters this is `playStep`.

1. Routine 8 (`PlayerCtrlRoutine`): `ctrlPart` split at `F.bgc`. `ctrlE` is applied to the input of `F.d.bgc`,
   the RAM the head hit reads (Mario's position after movement, scroll and offsets; the block buffer).
2. `blockMT` (`BlockObjMT_Updater`, `$AF19`): an outcome list between `F.d.gfx` and `F.blockObj`.
3. `engEndE`: applied to the input of `F.d.engEnd` (the area parser, which loads the castle's star flag).
4. `flag`: an outcome list in place of `F.d.flag` (`FlagpoleRoutine`, `$AF32`). The model does not track `$41C`
   so a slide run has two outcomes (`$41C = 0`: flag Y + 1; `≠ 0`: Y + 2).
-/
namespace Smb.Exec.Game
open Smb.Model.Play Smb.Sim

/-- `PlayerCtrlRoutine` up to the background collision (`ctrlPart` without `F.bgc` and `F.hole`). -/
def ctrlPre (F : Fns) (r : Ram) : Ram :=
  F.rel (F.offs (F.scroll (F.ctrl2 (movePart F (F.msPre (F.ctrlIn r))))))

/-- `GameEngine` after the enemy loop up to `BlockObjMT_Updater` (`enginePre` without `F.gfx`'s successor). -/
def enginePreG (F : Fns) (r : Ram) : Ram := F.gfx (F.rel (F.offs r))

/-- `GameEngine` after the flagpole up to the area parser (`enginePost` without `F.flag` and `F.engEnd`). -/
def enginePostMid (F : Fns) (r : Ram) : Ram := F.star (F.gameTimer r)

/-- `FnsO` and the four updaters. -/
structure FnsG (E : Type) where
  o : FnsO E
  /-- The head hit's effect on `E`, from the input of `F.d.bgc`. -/
  ctrlE : E → Ram → E
  /-- `BlockObjMT_Updater` (`$AF19` → `$AF1C`): wait or write. -/
  blockMT : E → Ram → List (Ram × E)
  /-- The area parser's effect on `E` (star-flag load), from the input of `F.d.engEnd`. -/
  engEndE : E → Ram → E
  /-- `FlagpoleRoutine` (`$AF32` → `$AF35`) as an outcome list. -/
  flag : E → Ram → List (Ram × E)

/-- `engineOut` with `blockMT` before `blockObj`, `flag` as an outcome list, and `engEndE` before `F.d.engEnd`. -/
def engineOutG {E : Type} (F : FnsG E) (e : E) (r : Ram) : List (Ram × E) :=
  (F.o.enemies e r).flatMap fun o =>
    (F.blockMT o.2 (enginePreG F.o.d o.1)).flatMap fun m =>
      (F.o.blockObj m.2 m.1).flatMap fun o' =>
        (F.flag o'.2 o'.1).flatMap fun f =>
          let p := enginePostMid F.o.d f.1
          [(F.o.d.engEnd p, F.engEndE f.2 p)]

/-- `routOut` with routine 8 split at `F.bgc`. -/
def routOutG {E : Type} (F : FnsG E) (e : E) (r : Ram) : List (Ram × E) :=
  if r 0x0E = 8 then
    let p := ctrlPre F.o.d r
    [(F.o.d.hole (F.o.d.bgc p), F.ctrlE e p)]
  else F.o.rout (r 0x0E) e r

def tailEngG {E : Type} (F : FnsG E) (o : Ram × E) : List (Ram × E) :=
  if 3 ≤ o.1 0x772 then engineOutG F o.2 o.1 else [(F.o.d.engSkip o.1, o.2)]

def coreOutG {E : Type} (F : FnsG E) (e : E) (r : Ram) : List (Ram × E) :=
  (routOutG F e (F.o.d.core r)).flatMap (tailEngG F)

def tailOutG {E : Type} (F : FnsG E) (e : E) (r : Ram) : List (Ram × E) :=
  if paused r then [(r, e)] else if inPlay r then coreOutG F e r else F.o.other e r

/-- **The game model's step for one handler run**, at the joypad pair `j₁ j₂`. -/
def playStepG {E : Type} (F : FnsG E) (j₁ j₂ : UInt8) (e : E) (r : Ram) : List (Ram × E) :=
  tailOutG F e (F.o.d.timers (F.o.d.pause ((r.set 0x6FC j₁).set 0x6FD j₂)))

/-- The trivial updaters: `playStepG` of these is `playStep` (`Smb.Model.Game.StepEq`). -/
def FnsG.trivial {E : Type} (F : FnsO E) : FnsG E :=
  { o := F, ctrlE := fun e _ => e, blockMT := fun e r => [(r, e)], engEndE := fun e _ => e,
    flag := fun e r => [(F.d.flag r, e)] }

end Smb.Exec.Game
