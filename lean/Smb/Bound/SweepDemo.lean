import Smb.Bound.SweepMenu

/-!
# The menu countdown can reach zero

Keep $717/$718 (the command cursor) so an expired demo is not joined
with a menu still waiting for Start. Pricing, the event test and all
coverage obligations are identical to the earlier title scan. The
larger search budget is not an assumed execution bound.
-/
namespace Smb.Bound.Sweep

def demoKeys : Keys := lateKeys ++ [0x717,0x718]

def advancesDemo (rows : List Node) (dst : Layer) (n : Nat) (src : Layer) : Bool :=
  drain (profile phased 145000 demoKeys) waitingMenu (catches rows handed) dst n src

end Smb.Bound.Sweep
