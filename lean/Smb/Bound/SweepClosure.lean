import Smb.Bound.SweepProfile

/-!
# Unmerged closure of handler rows

Choice of order, fuel and exit tests can depend on the *input* mask.
The entire proof uses these exact choices. No row may use another
row's results. Empty, timeout and unfinished scans cannot justify a
nonempty source by omission.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

abbrev Strategy := Node → Order × Nat

def catches (dst : List Node) (exit : Node → Bool) (v : Node) : Bool :=
  (dst.any fun t => v.sub t) || exit v

def closes (choose : Strategy) (exit : Node → Bool) (dst : List Node) (s : Node) : Bool :=
  let (ord,fuel) := choose s
  let r := run (ordered ord) fuel s
  r.todo.isEmpty && r.ends.all back &&
    r.ends.all (fun m => catches dst exit (entry m.node.g))

/-- Overlapping chunks and overlapping or duplicate masks are permitted.
The assembled theorem must cover all the proposed source masks. -/
def closesAll (choose : Strategy) (exit : Node → Bool) (src dst : List Node) : Bool :=
  src.all (closes choose exit dst)

end Smb.Bound.Sweep
