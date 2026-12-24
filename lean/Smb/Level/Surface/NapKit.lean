import Smb.Level.Surface.ScoreHints
import Smb.Level.Surface.LateTail
import Smb.Level.Surface.NapLoop

/-!
# How long a flat goomba stays flat: what is run

A goomba that is trodden flat (state 4) gets `$10` in its interval timer `$796+k`; at `$0E` it is erased, unless the enemies stand still in that frame, and only at 0 it gets on its feet (`ReviveStunned`). Here the slots 0 and 1
are followed with that timer, as in `ScoreKit`, but without the numbers. A flat goomba whose timer is not 0 does not get on its feet, but for the state 2, which it has where no floor is under it (`.fell`).
-/
namespace Smb.Level.Surface.Naps
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Score (paceC other moveR deads restR)

/-! ## What a slot holds -/

/-- A goomba on its feet, a flat one, one that has just been trodden flat, a flat one that falls, a defeated one, nothing, the star flag. -/
inductive Nap | walk | flat | fresh | fell | dead | off | flag
deriving DecidableEq, Repr
def footC (k : Foe) (s : List UInt8) : Cells := [(k.on, .set [1]), (k.kind, .set [6]), (k.state, .set s), (k.speed, .set [8, 0xF8])]
def Nap.cells (k : Foe) : Nap → Cells
  | .walk => footC k [0, 1, 2, 3]
  | .flat => footC k [4] ++ [(napT k, bytes fun u => 0 < u && u ≤ 0x10)]
  | .fresh => footC k [4] ++ [(napT k, .set [0x10])]
  | .fell => footC k [2]
  | .dead => deadC k
  | .off => offC k
  | .flag => flagC k

/-- What a turn starts with. -/
def starts : List Nap := [.walk, .flat, .dead, .off, .flag]
def Nap.next : Nap → List Nap
  | .walk => [.walk, .fresh, .dead, .off]
  | .flat => [.flat, .fell, .dead, .off]
  | .dead => [.dead, .off]
  | .off => [.off]
  | .flag => [.flag, .off]
  | q => [q]
/-- What a fireball makes of it. -/
def Nap.burns : Nap → List Nap
  | .walk => [.walk, .dead, .off]
  | .flat => [.flat, .dead, .off]
  | q => [q]

/-- What nobody else touches of a slot. -/
def slotL (k : Foe) : List UInt16 := [k.on, k.kind, k.state, napT k]
/-- The slots 2 to 5, and `$77F`. -/
def calm : List UInt16 := looks ++ [0x77F]
def bothL : List UInt16 := slotL 0 ++ [Foe.speed 0] ++ (slotL 1 ++ [Foe.speed 1])

/-! ## The checks -/

def otherC (k : Foe) (o : Nap) : Cells := if k = 0 then [] else match o with
  | .walk => footC 0 [0, 1, 2, 3, 4]
  | .dead => deadC 0
  | .off => offC 0
  | _ => flagC 0
def others : List Nap := [.walk, .dead, .off, .flag]
def ownCase (k : Foe) (o q : Nap) : LCase :=
  { held := bodyStack ++ (slotL (other k) ++ calm), loose := (napT k, .set [0, 0x10]) :: paceC (other k), pre := sorted ((q.cells k ++ otherC k o) ++ turnC k), posts := q.next.map fun q' => q'.cells k ++ turnC k }
def ownOk (h : String) (k : Foe) (o : Nap) : Bool := late.looseOk h (.set [k.x]) (.set [k.x]) 0xAF05 0xAF08 0xF9 (starts.map (ownCase k o))
def ownR0 : String := restR (turnR [0] ++ moveR 0)
def ownR1 (o : Nap) : String := restR (turnR [0, 1] ++ meetR ++ (if o == .walk then allR else "") ++ moveR 1)

def fireCase (p q : Nap) : LCase :=
  { held := bodyStack ++ ([napT 0, napT 1] ++ calm), loose := [], pre := sorted ((p.cells 0 ++ q.cells 1) ++ bodyC),
    posts := p.burns.flatMap fun p' => q.burns.map fun q' => (p'.cells 0 ++ q'.cells 1) ++ turnC 0 }
def fireOk (ps : List Nap) : Bool := late.looseOk (restR (turnR [0, 1] ++ hitR)) .top (.set [(0 : Foe).x]) 0xAEF6 0xAF05 0xF9 (ps.flatMap fun p => starts.map (fireCase p))

def stillKept (k : Foe) : List UInt16 := bodyStack ++ (bothL ++ (looksBut k ++ [0x77F]))
def stillOk (k : Foe) : Bool := late.familiesOk (turnR [k.val]) (.set [k.x]) 0xAF05 0xAF08 0xF9 (famOf (stillKept k) [tailCase (turnC k) (offC k) [offC k], tailCase (turnC k) (flagC k) [flagC k]])
def sixOk : Bool := late.familiesOk (turnR [5]) (.set [(5 : Foe).x]) 0xAF05 0xAF08 0xF9 (famOf (stillKept 5) Score.sixCases)
/-- The numbers' turns. -/
def passOk (k : Foe) : Bool := late.tripOk (turnR []) (some (0xAF05, [turnBox 0xAF05 0xF9 (k + 1) []])) none { held := bothL ++ calm } [] [turnBox 0xAF08 0xF9 k []] []

/-! ## The two ends of the frame -/

def timesL : List UInt16 := [napT 0, napT 1, 0x77F]
def front : Follow := { held := headKept.held ++ timesL, loose := headKept.loose }
def headJs : List (Station late) :=
  [(.must, pauseJoint late late_limits, front), (.opt, napJoint late loop_ok, front), (.gate, markJointAt late late_limits 0x8175, front),
    (.opt, scrollJoint late late_limits late_scroll, front), (.opt, latePowerJ, front), (.opt, sinkJoint late late_limits late_puts, front)]
def headOk : Bool := late.tripOk (lastHints ++ pole ++ slide) (some (0xAEF6, [bodyBox 0xAEF6])) none front (cuts2 headJs) [gateBox stRoam] []

/-- The sorts that the way to the end tells apart, by slot 0's state. -/
def Nap.cl : Nap → Nap | .fresh => .flat | .flag => .off | q => q
def Nap.states : Nap → VS
  | .walk => .set [0, 1, 2, 3]
  | .flat | .fresh => .set [4]
  | .fell => .set [2]
  | .dead => .set deads
  | _ => .top
def Nap.pre (q : Nap) : Cells := match q with | .off | .flag => [] | q => [(0x1E, q.states)]
def back (q : Nap) : Follow := { held := (bothL ++ calm).filter (· != 0x1E), loose := [(0x1E, q.states)] }
def tailJs (q : Nap) : List (Station late) := [(.opt, lateLoadJ, back q)]
def ends : List Nap := [.walk, .flat, .fell, .dead, .off]
def tailOk (q : Nap) : Bool := late.tripOk (tailHints ++ slide ++ "\ntrack 1e\n") none none (back q) (cuts2 (tailJs q)) [turnBox 0xAF08 0xF9 5 q.pre] []

/-! ## All checks -/

structure Checks : Prop where
  own0 : ∃ h, ownOk h 0 .off = true
  own1 : ∀ o ∈ others, ∃ h, ownOk h 1 o = true
  fire : ∀ p ∈ starts, ∃ ps, fireOk ps = true ∧ p ∈ ps
  still : ([2, 3, 4] : List Foe).all stillOk = true
  six : sixOk = true
  pass : ([0, 1, 2, 3, 4] : List Foe).all passOk = true
  head : headOk = true
  tail : ends.all tailOk = true

end Smb.Level.Surface.Naps
