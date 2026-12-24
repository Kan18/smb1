import Smb.Exec.Launch366

/-!
# The launch check when nothing pushes him in the first frame

`Smb.Exec.Launch366` lets a frame push him by a pixel without costing him speed. At rest with nothing solid beside him the first frame cannot do that: he gains
at most `cap` (16/256 of a pixel, the first step to the right). The layers start behind that frame. Where the first frame is known to be that short, 30 frames
from rest gain at most `goalStill`, that is 10416 less than 640 a frame. With a push in the first frame the loss is 10320.
-/
namespace Smb.Exec.Launch

/-- The states after a first frame that gained at most `cap`, each with its greatest gain. -/
def firstsX (cap : Nat) : XLayer := Id.run do
  let mut h : Std.HashMap LX Nat := {}
  for (t, d) in succAny start.x do
    let q := min d cap
    match h[t]? with
    | some r => if r < q then h := h.insert t q
    | none => h := h.insert t q
  return h.toArray

/-- Every state of the first layer of another check is in the start set `st`, with its gain cut down to `cap`. -/
def firstIn (from_ : XLayer) (goal K cap : Nat) (st : XLayer) : Bool :=
  (layersX from_ goal K)[1]!.toList.all fun e => st.toList.any fun s => decide (s.1 = e.1) && decide (min e.2 cap ≤ s.2)

/-- The most he gains in 30 frames, the first of them without a push. -/
def goalStill : Nat := 8784

/-- The frames behind the first. -/
def framesStill : Nat := 29

end Smb.Exec.Launch
