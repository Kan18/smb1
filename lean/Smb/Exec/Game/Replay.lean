import Smb.Exec.Game.Fast
import Smb.Exec.Game.TasData
import Smb.Exec.Game.Rout

/-!
# The TAS replay through the game step (library `SmbExec`, compiled)

Definitions only. `stepB` is `playStepG (fnsG (Fns0O.full G) starLoad)` written over `ByteArray`s with the wrappers
of `Fast.lean`, by hand (not proved equal; no bridge is proved). Every open `G` field is the identity and leaves a
tag in the outcome (`opens`), so a mismatch can be read against the open fields taken. `other` and `rout` are not
modelled (an error: "not covered"). The updaters are parameters (`Upd`), so that the test module can pass `Ext.lean`'s.
-/
namespace Smb.Exec.Game.Replay
open Smb.Model.Play Smb.Sim Smb.Exec.Play Smb.Exec.Game

/-! ## The data -/

def nib (c : Char) : UInt8 :=
  if c.isDigit then (c.toNat - '0'.toNat).toUInt8 else (c.toNat - 'a'.toNat + 10).toUInt8

def ofHexB (s : String) : ByteArray := Id.run do
  let cs := s.toList.toArray
  let mut b := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    b := b.push (nib cs[2 * i]! * 16 + nib cs[2 * i + 1]!)
  return b

def rd16 (b : ByteArray) (i : Nat) : Nat := (b.get! i).toNat + 256 * (b.get! (i + 1)).toNat

/-- The 1,908 TAS handler-entry RAMs (`$000-$7FF`), frames 32–1942, in order. -/
def entries : Array ByteArray := Id.run do
  let d := ofHexB TasData.ramHex
  let n := rd16 d 0
  let mut pos := 2
  let mut cur := ByteArray.mk (Array.replicate 0x800 0)
  let mut acc : Array ByteArray := #[]
  for _ in [0:n] do
    let k := rd16 d pos
    pos := pos + 2
    for _ in [0:k] do
      cur := cur.set! (rd16 d pos) (d.get! (pos + 2))
      pos := pos + 3
    acc := acc.push cur
  return acc

/-- The controller-1 byte of the run from entry `k`. -/
def pads : ByteArray := ofHexB TasData.padHex

/-! ## `canon` (a copy of `Smb.Model.Game.track`, checked equal in the test) -/

def trkAll : List UInt16 :=
  [0x770, 0x772, 0x77F, 0x747, 0x776, 0x777, 0x009, 0x75F, 0x75C, 0x760, 0x74E, 0x759, 0x753, 0x77A, 0x754, 0x756,
   0x75A, 0x75B, 0x75D, 0x761, 0x762, 0x763, 0x764, 0x766, 0x767, 0x7FC, 0x7FD, 0x76A, 0x76B, 0x769, 0x752, 0x751,
   0x7A0, 0x7A2, 0x780, 0x73C, 0x71E, 0x71F, 0x758]
def trkArea : List UInt16 := [0x750, 0x757, 0x7F8, 0x7F9, 0x7FA]

def trackX (r : Ram) (i : UInt16) : Bool :=
  Mcell i && !(i == 0x6FC || i == 0x6FD) &&
    (if r 0x770 != 1 then trkAll.contains i
     else if r 0x772 == 0 then trkAll.contains i || trkArea.contains i
     else if 0x300 ≤ i && i < 0x400 then r 0x772 == 3
     else if i == 0x41C then false
     else if i == 0xD4 then r 0x1B == 0x30
     else true)

def canonCell (b : ByteArray) (i : UInt16) : UInt8 := if trackX (toFn b) i then b.get! i.toNat else 0

/-- The first cell where `canon a` and `canon b` differ. -/
def canonDiff (a b : ByteArray) : Option UInt16 :=
  (List.range 0x800).findSome? fun i =>
    let c := i.toUInt16
    if canonCell a c != canonCell b c then some c else none

/-- `canonDiff` with the cells `skip` left out (a diagnostic). -/
def canonDiffEx (skip : List UInt16) (a b : ByteArray) : Option UInt16 :=
  (List.range 0x800).findSome? fun i =>
    let c := i.toUInt16
    if !skip.contains c && canonCell a c != canonCell b c then some c else none

/-! ## The step -/

structure Out (E : Type) where
  ram : ByteArray
  e : E
  opens : List String

structure Upd (E : Type) where
  /-- `ctrlE`, from `bgc`'s input and output. -/
  ctrlE : E → ByteArray → ByteArray → E
  enemies : E → ByteArray → List (ByteArray × E)
  blockMT : E → ByteArray → List (ByteArray × E)
  engEndE : E → ByteArray → E
  /-- `BlockObjectsCore` (`$AF1C`, after `blockMT`): identity on the model cells; `Ext` gives it `E` outcomes. -/
  blockObj : E → ByteArray → List (ByteArray × E) := fun e b => [(b, e)]
  /-- At the timers row, from its input : default the identity. -/
  timersE : E → ByteArray → E := fun e _ => e

abbrev T := ByteArray × Option String

def msPreT (b : ByteArray) : T :=
  if toFn b 0x1D = 3 then (b, some "msPre") else (writesB msPreApply msPreW b, none)

def moveT (b : ByteArray) : T :=
  let r := toFn b
  let s := r.set 0x789 0x18
  if r 0x70B ≠ 0 then (b, some "noMove")
  else if r 0x1D = 0 then (writesB (fun r => onGroundApply (r.set 0x789 0x18)) groundW b, none)
  else if r 0x1D = 1 then
    (if s 0x70E = 0 ∧ s 0x9F + 0x40 < 0x80 ∧ s 0x704 = 0 then
      (writesB (fun r => jumpSwimApply (r.set 0x789 0x18)) airW b, none)
    else (mat s, some "jumpSwim"))
  else if r 0x1D = 2 then
    (if s 0x70E = 0 ∧ s 0x9F + 0x40 < 0x80 then
      (writesB (fun r => fallingApply (r.set 0x789 0x18)) airW b, none)
    else (mat s, some "falling"))
  else (b, some "climb")

def bgcT (b : ByteArray) : T :=
  let r := toFn b
  if bgcOk r then (writeCells b bgcW (bgcRaw r), none) else (b, some "bgc")

def holeT (b : ByteArray) : T :=
  if holeNear (toFn b) then (stageB holeApply b, none) else (b, some "hole")

def flagT (b : ByteArray) : T :=
  let r := toFn b
  if flagHere r then
    (if (flagSliding r && flagDone r && !flagOk r) = true then (b, some "flag") else (stageB flagApply b, none))
  else (b, none)

def gtT (b : ByteArray) : T :=
  let r := toFn b
  if decide (gtIdle r) then (b, none) else if decide (clockZero r) then (b, some "gameTimer")
  else (stageB gameTimerApply b, none)

def engEndT (b : ByteArray) : T :=
  if engIdle (toFn b) then (stageB engIdleApply b, none) else (b, some "engEnd")

def tags (l : List (Option String)) : List String := l.filterMap id

/-- `PlayerCtrlRoutine` (`ctrlPart (Fns0.full G)`, open fields tagged): the output, the tags, and `bgc`'s input. -/
def ctrlPartT (b : ByteArray) : ByteArray × List String × ByteArray :=
  let b := stageB ctrlInApply b
  let (b, o1) := msPreT b
  let (b, o2) := moveT b
  let b := stageB ctrl2Apply b
  let b := stageB scrollApply b
  let p := stageB relApply b
  let (b, o3) := bgcT p
  let (b, o4) := holeT b
  (b, tags [o1, o2, o3, o4], p)

/-- `Fns0` with every open field the identity: used only for the proved parts (`scroll`) in the routines. -/
def idG : Fns0 :=
  { msPre := id, noMove := id, climb := id, jumpSwim := id, falling := id, bgc := id, hole := id,
    flag := id, gameTimer := id, engEnd := id }

/-- The routines of `Rout.lean` for `$0E = k`, over `ByteArray`s (`AutoControlPlayer`'s `PlayerCtrlRoutine` by
`ctrlPartT`); `none`: not modelled. `on k`: the routine is plugged in. -/
def routT (on : UInt8 → Bool) (k : UInt8) (b : ByteArray) : Option (ByteArray × List String) :=
  let r := toFn b
  if !on k then none
  else if k == 5 then
    let (c, op, _) := ctrlPartT (b.set! 0x6FC 1)
    some (stageB endLevelTail c, op)
  else if k == 2 then
    let a := sidePipeJoy r
    let (c, op, _) := ctrlPartT ((b.set! 0x57 (if a = 0 then 0 else 8)).set! 0x6FC a)
    some (stageB (chgAreaPipe 2) c, op)
  else if k == 3 then some (stageB (verticalPipeEntry idG.full) b, [])
  else if k == 7 then
    if r 0x752 ≠ 2 ∧ r 0xCE < 0x30 then
      let (c, op, _) := ctrlPartT (b.set! 0x6FC 0)
      some (c, op)
    else (playerEntrance idG.full r).map fun r' => (mat r', [])
  else if k == 0 then (entranceSetup r).map fun r' => (mat r', [])
  else none

/-- `GameEngine` or its skip after the player's routine, with the open tags `op` so far. -/
def engTail {E : Type} (U : Upd E) (e : E) (b : ByteArray) (op : List String) : List (Out E) :=
  if toFn b 0x772 < 3 then [⟨b, e, op⟩]
  else
    (U.enemies e b).flatMap fun (b1, e1) =>
      let b1 := stageB gfxApply (stageB relApply b1)
      (U.blockMT e1 b1).flatMap fun (b2, e2) =>
      (U.blockObj e2 b2).flatMap fun (b2, e2) =>
        ([0, 1] : List UInt8).map fun v =>
          let (b3, o5) := flagT (b2.set! 0x41C v)
          let (b4, o6) := gtT b3
          let e4 := U.engEndE e2 b4
          let (b5, o7) := engEndT b4
          ⟨b5, e4, op ++ tags [o5, o6, o7]⟩

/-- One handler run from entry RAM `b0` at joypads `j₁ j₂`: the outcomes, or why the run is not covered. -/
def stepB {E : Type} (U : Upd E) (on : UInt8 → Bool) (j₁ j₂ : UInt8) (e : E) (b0 : ByteArray) :
    Except String (List (Out E)) :=
  let b := (b0.set! 0x6FC j₁).set! 0x6FD j₂
  let b := stageB pauseSt b
  let e := U.timersE e b
  let b := stageB timersApply b
  let r := toFn b
  if paused r then .ok [⟨b, e, []⟩]
  else if !inPlay r then .error "other"
  else
    let b := stageB coreApply b
    let k := toFn b 0x0E
    if k == 8 then
      let (c, op, p) := ctrlPartT b
      .ok (engTail U (U.ctrlE e p c) c op)
    else match routT on k b with
      | some (c, op) => .ok (engTail U e c (s!"rout{k}" :: op))
      | none => .error s!"rout {k}"

end Smb.Exec.Game.Replay
