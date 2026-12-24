import Smb.Exec.PoleRight

/-!
# At the foot of the flagpole, held by the right edge of the screen

The edge takes 1 to 4 pixels off what his speed has given him, and the speed, unless Left is held. He was at most a pixel right of the place where it holds him, so he loses no more than a pixel
in the frame. `edgeOk`: held at pixel 3164 or left of it, he stays in the closed set of `rightOk`, and does not rise at `$A6` with the pole in reach. Held on the other side of the block he can leave the set.
-/
namespace Smb.Exec.PoleRight
open Smb.Exec.Launch Smb.Exec.PoleBase

/-- `after`, if the edge takes `k` pixels. `keep`: and leaves him his speed; `stop`: something else stops him. -/
def held (s : RS) (w : LX × Way) (k : Int) (keep stop : Bool) : RS :=
  let q := s.q + sv w.1.v - 16 * k
  let v := if keep then w.1.v else 0
  let o := base (q / 16) w.2.low w.2.feet w.2.up v (dir w.1.v (w.1.md == 1))
  ⟨q + 16 * o.1, stoppedL w.1 (if o.2 || stop then 0 else v), if w.2.up && !risesOn (q / 16) true then .falls else w.2.to⟩

/-- How many pixels it can take, at pixel 3164 or left of it. -/
def cuts (q : Int) (v : UInt8) : List Int := ([1, 2, 3, 4] : List Int).filter fun k => q / 16 - 1 ≤ (q + sv v) / 16 - k && (q + sv v) / 16 - k ≤ 3164

/-- The frames in which the edge holds him. -/
def holds (t : Tab × Tab) (s : RS) : List RS := (ways t s).flatMap fun w => (cuts s.q w.1.v).flatMap fun k => [held s w k false false, held s w k true false, held s w k true true]

/-- He would rise at `$A6` with the pole in reach. -/
def lowHeld (t : Tab × Tab) (s : RS) : Bool :=
  s.mode == .f1 && (t.2[keyNo s.x]!).any fun p => (cuts s.q p.v).any fun k => inReach ((s.q + sv p.v) / 16 - k)

def closedHeld (t : Tab × Tab) (h : ByteArray) : Bool :=
  spots.all fun q => keys.all fun x => modes.all fun m =>
    let s : RS := ⟨q, x, m⟩
    !inSet h s || (!lowHeld t s && (holds t s).all fun z => loose z || inSet h z)

def edgeOk : Bool :=
  let t := tabs ()
  closedHeld t (met t)

end Smb.Exec.PoleRight
