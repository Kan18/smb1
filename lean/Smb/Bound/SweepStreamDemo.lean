import Smb.Bound.SweepDemo
import Smb.Bound.SweepStream

/-! # Match every post-demo title reset against the streamed copy checker. -/
namespace Smb.Bound.Sweep

/-- A late Start from demo playback can differ in temporary RAM.
Run these first loading handlers, too, until the old invariant
really covers the returning state. Never assume that it does. -/
def waitingStream (rows : List Node) (s : Node) : Bool :=
  waitingMenu s || (preControl s && !catches rows handed s)

def advancesStream (rows : List Node) (dst : Layer) (n : Nat) (src : Layer) : Bool :=
  drain (profile streamed 145000 demoKeys) (waitingStream rows) (catches rows handed) dst n src

end Smb.Bound.Sweep
