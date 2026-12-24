import Smb.Level.Surface.LatePower
import Smb.Level.Surface.LateTail
import Smb.Level.Play.LooseStretch

/-!
# How often the goombas can still score: what is run

`$12C+k`, the time of slot `k`'s number, is set to `$30` when the enemy in the slot scores, and goes down by one in every turn of its number; the points are added as it goes from `$2B` to `$2A`. (It stands still when
`$110+k` is 0, as behind `EraseEnemyObject`; then nothing is added.) Here one enemy's turn is run, and the fireballs before the turns: the time stays as it is, or it gets `$30`, and that only while the goomba falls
from walking to flat, from either to defeated, or from any of them to gone (`Goon.next`). The last one is real: a defeated goomba that has fallen below the screen is erased in the middle of its turn
(`SprObjectOffscrChk`), the turn goes on, and `PlayerEnemyCollision` takes the empty slot for a live enemy, so it can score once more.

Of the map, of the heights and of what Mario does nothing is said, so whatever hits the goomba is allowed. Then a flat goomba can get on its feet again (`.flat` to `.walk`): without a floor under it `EnemyBGCStateData`
makes 2 of the state 4, and `ReviveStunned` makes 0 of it when its interval timer is 0. That is counted as an event of its own.
-/
namespace Smb.Level.Surface.Score
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- The time of slot `k`'s number. -/
def numT (k : Foe) : UInt16 := 0x12C + k.val.toUInt16
def deads : List UInt8 := [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]

/-! ## What a slot holds -/

/-- What slot 0 or 1 holds, as far as it can score: a goomba on its feet, a flat one, one on its feet with a new number, a flat one with a new number, a defeated one, a defeated one with a new number, nothing, the star flag. -/
inductive Goon | walk | flat | woke | stuck | dead | limp | off | flag
deriving DecidableEq, Repr
def Goon.all : List Goon := [.walk, .flat, .woke, .stuck, .dead, .limp, .off, .flag]
def paceC (k : Foe) : Cells := [(k.speed, .set [8, 0xF8])]
/-- A time below `$30`, the new time, and any time there can be. -/
def early (k : Foe) : Cells := [(numT k, bytes (· < 0x30))]
def newC (k : Foe) : Cells := [(numT k, .set [0x30])]
def some_ (k : Foe) : Cells := [(numT k, bytes (· ≤ 0x30))]
def footC (k : Foe) (s : List UInt8) : Cells := [(k.on, .set [1]), (k.kind, .set [6]), (k.state, .set s)] ++ paceC k
def Goon.cells (k : Foe) : Goon → Cells
  | .walk => footC k [0, 1, 2, 3] ++ early k
  | .flat => footC k [4] ++ early k
  | .woke => footC k [0, 1, 2, 3] ++ newC k
  | .stuck => footC k [4] ++ newC k
  | .dead => deadC k ++ early k
  | .limp => deadC k ++ newC k
  | .off => offC k ++ some_ k
  | .flag => flagC k ++ some_ k

/-- **What a turn can make of it.** No goomba gets a new time and stays what it is. -/
def Goon.next : Goon → List Goon
  | .walk => [.walk, .flat, .stuck, .dead, .limp, .off]
  | .flat => [.flat, .walk, .dead, .limp, .off]
  | .woke => [.woke, .stuck, .limp, .off]
  | .stuck => [.stuck, .woke, .limp, .off]
  | .dead => [.dead, .off]
  | .limp => [.limp, .off]
  | .off => [.off]
  | .flag => [.flag, .off]
/-- Only a goomba gets a new time. -/
def Goon.up : Goon → Bool | .off | .flag => false | _ => true
def Goon.loose (k : Foe) (q : Goon) : Cells := if q.up then [(numT k, .set [0x30])] else []
def Goon.held (k : Foe) (q : Goon) : List UInt16 := if q.up then [] else [numT k]

/-- The defeated ones are one for a fireball, which does not touch them. -/
def Goon.hot : Goon → Goon | .limp => .dead | q => q
def Goon.hotC (k : Foe) : Goon → Cells
  | .dead => deadC k ++ some_ k
  | q => q.cells k
/-- What a fireball can hit, and what it makes of it. -/
def Goon.fair : Goon → Bool | .walk | .flat | .woke | .stuck => true | _ => false
def Goon.burns (q : Goon) : List Goon := if q.fair then [q, .dead, .off] else [q]
def Goon.hotL (k : Foe) (q : Goon) : Cells := if q.fair then [(numT k, .set [0x30])] else []
def Goon.hotH (k : Foe) (q : Goon) : List UInt16 := if q.fair then [] else [numT k]

def other (k : Foe) : Foe := if k = 0 then 1 else 0
/-- What nobody else touches of a slot. -/
def slotL (k : Foe) : List UInt16 := [k.on, k.kind, k.state, numT k]
/-- The slots 2 to 5, and the times of 2 to 4. -/
def calm : List UInt16 := looks ++ [numT 2, numT 3, numT 4]

/-! ## The checks -/

/-- The times lie in the stack page, below the stack: they are kept there, and with every routine. -/
def pinned (h : String) : String := h.replace " 58-59" " 58-59 12c-130" ++ "\npin 12c 130\ntrack 12c 130\n"

/-- The routines that move an enemy or test it are taken apart by slot `k`'s state. -/
def moveR (k : Foe) : String := String.join (["c905", "bf02", "bf0f", "bf63", "bfad", "c998", "dc41", "dc52", "e143", "da11", "da33"].map fun f => s!"psplit {f} {hex (0x1E + k.val)}\n") ++
  s!"splitcb {hex (0x1E + k.val)} 8000 ffff 4 5\n"

/-- What is kept of the other goomba in slot 1's turn. -/
def otherC (k : Foe) (o : Goon) : Cells := if k = 0 then [] else match o with
  | .walk => footC 0 [0, 1, 2, 3, 4]
  | .dead => deadC 0
  | .off => offC 0
  | _ => flagC 0
def others : List Goon := [.walk, .dead, .off, .flag]
/-- Slot `k`'s own turn beside `o`. The other goomba may be turned round. -/
def ownCase (k : Foe) (o q : Goon) : LCase :=
  { held := bodyStack ++ (q.held k ++ (slotL (other k) ++ calm)), loose := q.loose k ++ paceC (other k), pre := sorted ((q.cells k ++ otherC k o) ++ turnC k), posts := q.next.map fun q' => q'.cells k ++ turnC k }
def ownOk (h : String) (k : Foe) (o : Goon) (qs : List Goon) : Bool := late.looseOk (pinned h) (.set [k.x]) (.set [k.x]) 0xAF05 0xAF08 0xF9 (qs.map (ownCase k o))

/-- Which of the slots 2 to 4 hold the star flag; the others are empty. -/
def restC (f : Foe → Bool) : Cells := [2, 3, 4].flatMap fun k : Foe => if f k then flagC k else offC k
def rests : List (Foe → Bool) := [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c k => if k = 2 then a else if k = 3 then b else c
/-- The fireballs, up to slot 0's turn. -/
def fireCase (p q : Goon) (f : Foe → Bool) : LCase :=
  { held := bodyStack ++ (p.hotH 0 ++ (q.hotH 1 ++ calm)), loose := p.hotL 0 ++ q.hotL 1, pre := sorted ((p.hotC 0 ++ q.hotC 1) ++ (restC f ++ bodyC)),
    posts := p.burns.flatMap fun p' => q.burns.map fun q' => (p'.hotC 0 ++ q'.hotC 1) ++ turnC 0 }
def hots : List Goon := [.walk, .flat, .woke, .stuck, .dead, .off, .flag]
def fireOk (h : String) (ps : List Goon) : Bool := late.looseOk (pinned h) .top (.set [(0 : Foe).x]) 0xAEF6 0xAF05 0xF9 (ps.flatMap fun p => hots.flatMap fun q => rests.map (fireCase p q))
def fireHints : String := turnR [0, 1] ++ hitR

/-- The other slots' turns leave the two goombas alone. -/
def bothL : List UInt16 := slotL 0 ++ [Foe.speed 0] ++ (slotL 1 ++ [Foe.speed 1])
def stillKept (k : Foe) : List UInt16 := bodyStack ++ (bothL ++ (looksBut k ++ [numT 2, numT 3, numT 4]))
def stillOk (k : Foe) : Bool := late.familiesOk (turnR [k.val]) (.set [k.x]) 0xAF05 0xAF08 0xF9 (famOf (stillKept k) [tailCase (turnC k) (offC k) [offC k], tailCase (turnC k) (flagC k) [flagC k]])
def sixCases : List Case := tailCase (turnC 5) (offC 5) [offC 5] :: ([0x2E, 0x30, 0x31] : List UInt8).map fun v => tailCase (turnC 5) (itemC v) [offC 5, itemC v]
def sixOk : Bool := late.familiesOk (turnR [5]) (.set [(5 : Foe).x]) 0xAF05 0xAF08 0xF9 (famOf (stillKept 5) sixCases)

/-- The turn of slot `k`'s number: its time goes down or stands still, the others stay. -/
def times : List (VS × VS) :=
  [(bytes (· < 0x2B), bytes (· < 0x2B)), (.set [0x2B], .set [0x2A, 0x2B]), (.set [0x2C, 0x2D, 0x2E, 0x2F], .set [0x2B, 0x2C, 0x2D, 0x2E, 0x2F]), (.set [0x30], .set [0x2F, 0x30])]
def numKept (k : Foe) : List UInt16 := bodyStack ++ (bothL ++ calm).filter (· != numT k)
def numCase (k : Foe) (t : VS × VS) : LCase := { held := numKept k, loose := [], pre := sorted ((numT k, t.1) :: turnC k), posts := [(numT k, t.2) :: turnC (k + 1)] }
def numOk (k : Foe) : Bool := late.looseOk (pinned (turnR [])) (.set [k.x]) (.set [(k + 1).x]) 0xAF08 0xAF05 0xF9 (times.map (numCase k))
/-- The number of a slot that never scored. -/
def zeroC (k : Foe) : Cells := [(numT k, .set [0])]
def passCase (k : Foe) : LCase := { held := bodyStack ++ (bothL ++ calm), loose := [], pre := sorted (zeroC k ++ turnC k), posts := [turnC (k + 1)] }
def passOk (k : Foe) : Bool := late.looseOk (pinned (turnR [])) (.set [k.x]) (.set [(k + 1).x]) 0xAF08 0xAF05 0xF9 [passCase k]

/-! ## The two ends of the frame -/

def numL : List UInt16 := [numT 0, numT 1, numT 2, numT 3, numT 4]
def front : Follow := { held := headKept.held ++ numL, loose := headKept.loose }
def headJs : List (Station late) := lateHead.map fun j => (j.1, j.2.1, front)
def headOk : Bool := late.tripOk (lastHints ++ pole ++ slide) (some (0xAEF6, [bodyBox 0xAEF6])) none front (cuts2 headJs) [gateBox stRoam] []

/-- A hammer clears bit 3 of the state of the enemy that threw it, so slot 0's state is followed only within its sort. -/
def Goon.states : Goon → VS
  | .walk | .woke => .set [0, 1, 2, 3]
  | .flat | .stuck => .set [4]
  | .dead | .limp => .set deads
  | _ => .top
def Goon.pre (q : Goon) : Cells := match q with | .off | .flag => [] | q => [(0x1E, q.states)]
def back (q : Goon) : Follow := { held := (bothL ++ calm).filter (· != 0x1E), loose := [(0x1E, q.states)] }
def tailJs (q : Goon) : List (Station late) := [(.opt, lateLoadJ, back q)]
def tailOk (q : Goon) : Bool := late.tripOk (tailHints ++ slide ++ "\ntrack 1e\n") none none (back q) (cuts2 (tailJs q)) [turnBox 0xAF08 0xF9 5 q.pre] []

/-! ## All checks -/

structure Checks : Prop where
  own0 : ∀ q : Goon, ∃ h qs, ownOk h 0 .off qs = true ∧ q ∈ qs
  own1 : ∀ q : Goon, ∀ o ∈ others, ∃ h qs, ownOk h 1 o qs = true ∧ q ∈ qs
  fire : ∀ p ∈ hots, ∃ h ps, fireOk h ps = true ∧ p ∈ ps
  still : ([2, 3, 4] : List Foe).all stillOk = true
  six : sixOk = true
  num : ([0, 1] : List Foe).all numOk = true
  pass : ([2, 3, 4] : List Foe).all passOk = true
  head : headOk = true
  tail : ([.walk, .flat, .dead, .off] : List Goon).all tailOk = true

end Smb.Level.Surface.Score
