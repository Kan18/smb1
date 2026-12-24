import Smb.Level.Leg

/-!
# World 1-1 as a list of sections: an earlier design

`OpenLegs` lists every section of the level. Its fields are the only things `bound_1943` assumes, so
an empty list of open legs is the finished theorem. The finished proof does not go this way: see `Smb.Level.any_1943` in `OneOneExact`.

`due` is the fewest frames charged since frame 32 before a class of entry states can be met. The last leg
has to be safe until 1,910, and the rest of the proof has no slack: a class met earlier than its due
time is a leg that has not been proved tightly enough, or a counterexample to the bound.

The fast route is `title`, `walk`, `descent`, `room`, `side`, `rise`, `pole`. The others are what else a
player can do: stay on the surface, or die and start the level again.
-/
namespace Smb.Level.OneOne
open Smb.Plan Smb.Hardware Smb.Level

/-- The sections, named after where they start. -/
inductive Section
  | title | walk | descent | room | side | rise | surface | pole | dying
  deriving DecidableEq, Repr

/-- Frames charged before a section can start. -/
def due : Section → Nat
  | .title => 0
  | .walk => 163
  | .descent => 531
  | .room => 622
  | .side => 733
  | .rise => 1015
  | .surface => 163
  | .pole => 1255
  | .dying => 163

/-- The whole of what remains. -/
structure OpenLegs where
  /-- The entry states a section can start in. -/
  starts : Section → Cls
  /-- No section starts early. -/
  late : ∀ s q c, starts s q c → due s ≤ q
  /-- The handler's first entry is the title screen's. -/
  boot : ∀ c, Boot.Start c → starts .title 0 c
  /-- From the start of a section until another one starts, every frame is safe and stays in 1-1. -/
  leg : ∀ s, Leg oneOne 1910 (starts s) fun q c => ∃ s', starts s' q c

/-- **No input shorter than 1,943 frames leaves World 1-1**, from the open legs. -/
theorem bound_1943 (o : OpenLegs) : CpuCleanBound 1943 :=
  (bound_oneOne 1943).1 (bound_of_graph oneOne 1910 o.starts (fun c h => ⟨.title, o.boot c h⟩) o.leg)

#print axioms bound_1943
end Smb.Level.OneOne
