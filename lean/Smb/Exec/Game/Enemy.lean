import Smb.Exec.Play.Step

/-!
# The enemy slot's first outcomes (library `SmbExec`, compiled)

Definitions only, applied to the RAM at the enemy loop's input (`$AF01`), on the tracked cells and the star flag's
part of `Ext` (`SF`, the triple `Ext.starFlag`: state, `Y`, interval timer read when `$746 ≥ 4`). `Ext.lean`'s
`enemiesE` puts them together with `loopOuts` as the "no event" base.

* `sfTick`: the interval timers' tick for the star flag's timer (`$796+x`, in `$780-$7A3`, stepped by
  `timersApply` when `$77F` wraps), read off the RAM after the tick: `$77F = $14` and `$747 = 0`.
* `starFlagTasks`: `RunStarFlagObj` (`smbdis.asm` `$D2D9`), exact but for
  two waits the model does not track, each a two-outcome choice: the fireworks' start (the
  enemy loader's frenzy slot, only when `$78F = 0`) and `DelayToAreaEnd`'s end (the castle music).
* `stomp`: `Player_Y_Speed` := `$FC`, allowed on even frames (`$09`), in
  routine 8, with Mario X ≤ `f/2 + 11` for `front = some f`.
-/
namespace Smb.Exec.Game
open Smb.Model.Play

abbrev SF := Option (UInt8 × UInt8 × UInt8)

/-- The star flag's interval timer after the timers' tick (`$77F` reloaded this run, timers not frozen). -/
def sfTick (r : Ram) : SF → SF
  | some (s, y, t) => if r 0x746 ≥ 4 ∧ r 0x77F = 0x14 ∧ r 0x747 = 0 ∧ t ≠ 0 then some (s, y, t - 1) else some (s, y, t)
  | none => none

def clockZero' (r : Ram) : Bool := r 0x7F8 == 0 && r 0x7F9 == 0 && r 0x7FA == 0

/-- `DigitsMathRoutine` with modifier −1 on the clock's last digit: a decimal clock one lower. -/
def clockDec (r : Ram) : Ram :=
  let v := (r 0x7F8).toNat * 100 + (r 0x7F9).toNat * 10 + (r 0x7FA).toNat - 1
  ((r.set 0x7F8 (v / 100).toUInt8).set 0x7F9 (v / 10 % 10).toUInt8).set 0x7FA (v % 10).toUInt8

/-- **`RunStarFlagObj`**, from the task `$746` (after `PlayerEndLevel`'s increment in the same run). -/
def starFlagTasks (sf : SF) (r : Ram) : List (Ram × SF) :=
  match sf with
  | none => [(r, none)]
  | some (s, y, t) =>
    let task := r 0x746
    if task = 1 then
      let d := r 0x7FA
      let (st, fc) : UInt8 × UInt8 := if d = 1 then (5, 1) else if d = 3 then (3, 3) else if d = 6 then (0, 6) else (0, 0xFF)
      [((r.set 0x6D7 fc).set 0x746 2, some (if d = 1 ∨ d = 3 ∨ d = 6 then st else 0, y, t))]
    else if task = 2 then
      if clockZero' r then [(r.set 0x746 3, sf)] else [(clockDec r, sf)]
    else if task = 3 then
      if y ≥ 0x72 then [(r, some (s, y - 1, t))]
      else
        let c := r 0x6D7
        if c ≠ 0 ∧ c < 0x80 then
          (if r 0x78F = 0 then [(r, sf), ((r.set 0x6D7 (c - 1)).set 0x78F 0x20, sf)] else [(r, sf)])
        else [(r.set 0x746 4, some (s, y, 6))]
    else if task = 4 then
      (if t = 0 then [(r, sf), (r.set 0x746 5, sf)] else [(r, sf)])
    else [(r, sf)]

/-- `EV_STOMP` may happen at RAM `r` under the bound `front`. -/
def stompOk (front : Option Nat) (r : Ram) : Bool :=
  r 0x09 &&& 1 == 0 && r 0x0E == 8 &&
    (match front with
     | none => true
     | some f => decide (256 * (r 0x6D).toNat + (r 0x86).toNat ≤ f / 2 + 11))

/-- **The stomp**: `Player_Y_Speed` := `$FC` (the enemy's own cells are not in the model). -/
def stomp (r : Ram) : Ram := r.set 0x9F 0xFC

/-! ## Hurt and die -/

/-- The guard for both: `$09` even, the engine at 8, no injury timer (`$79E`), no star (`$79F`). The ROM
path (`PlayerEnemyCollision` 11293, `InjurePlayer` 11401) needs at least these. -/
def contactOk (r : Ram) : Bool :=
  r 0x09 &&& 1 == 0 && r 0x0E == 8 && r 0x79E == 0 && r 0x79F == 0

/-- `ForceInjury` with status ≠ 0 (11405-11425): `$756` := 0 (A is 0 from `InjurePlayer`'s `lda InjuryTimer`),
`$79E` := 8, `$0E` := `$0A`, `$1D` := 1, `$747` := `$FF`, `$775` := 0. -/
def hurt (r : Ram) : Ram :=
  (((((r.set 0x756 0).set 0x79E 8).set 0x0E 0x0A).set 0x1D 1).set 0x747 0xFF).set 0x775 0

/-- `KillPlayer` (11427-11433, then `SetKRout`): `$57` := 0, `$9F` := `$FC`, `$0E` := `$0B`, `$1D` := 1, `$747` :=
`$FF`, `$775` := 0. -/
def die (r : Ram) : Ram :=
  (((((r.set 0x57 0).set 0x9F 0xFC).set 0x0E 0x0B).set 0x1D 1).set 0x747 0xFF).set 0x775 0

def hurtOk (r : Ram) : Bool := contactOk r && r 0x756 != 0
def dieOk (r : Ram) : Bool := contactOk r && r 0x756 == 0

end Smb.Exec.Game
