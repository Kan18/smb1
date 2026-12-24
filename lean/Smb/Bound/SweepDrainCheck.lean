import Smb.Bound.SweepProfile
import Smb.Bound.SweepPose

/-! Executable portion of the delayed-start checker. -/
namespace Smb.Bound.Sweep

def pending (w : Layer) (keep : Node → Bool) : Layer :=
  { w with ready := w.ready.filter keep }

def drain (q : Policy) (keep exit : Node → Bool) (dst : Layer) : Nat → Layer → Bool
  | 0,src => encompasses dst src
  | n+1,src =>
    let r := (pending src keep).result q
    (src.ready.all fun s => keep s || exit s) && r.1 && drain q keep exit dst n r.2

end Smb.Bound.Sweep
