import Smb.Sim.RomLeaves

/-!
# Explicit exit stacks for the E12 leaves

The handler already uses the checked exit stacks via `done_sprT0` and
`done_engSkip`. Clients of the ordinary `Spec.check` interface can use
the records below with `segOk_of_check` or `segM_of_check`.
-/
namespace Smb.Sim.Leaf.StackCase

/-- Giving the ordinary checker the exit S used by the explicit checker
preserves the entire check, including its entry and protected RAM. -/
theorem check_with_sOut (L : Spec) (s : UInt8) :
    ({ L with sOut := s } : Spec).check = L.checkS s := rfl

def sprT0 : Spec := { spec_sprT0 with sOut := 0xFB }
def engSkip : Spec := { spec_engSkip with sOut := 0xFB }

theorem check_sprT0 : sprT0.check = true :=
  (check_with_sOut spec_sprT0 0xFB).trans Leaf.check_sprT0

theorem check_engSkip : engSkip.check = true :=
  (check_with_sOut spec_engSkip 0xFB).trans Leaf.check_engSkip

#print axioms check_with_sOut
#print axioms check_sprT0
#print axioms check_engSkip

end Smb.Sim.Leaf.StackCase
