import Smb.Exec.LaunchStill

/-!
# The launch check with frames of air

`Smb.Exec.Launch366` leaves `$1D` free in every frame. Here a jump keeps him in the air for a number of frames, and he leaves the ground without a jump only from
some place on. A state is `LS`: his speed cells and the frames of air still certain (`a = 0` on the ground, `a ≥ 1` in the air with `a - 1` more frames certainly in
the air). A frame is one of `succAny`'s, and the counter goes with it:
- from the ground, a run of his routine with `$1D = 0` leaves him there, or, if he has gained at least `ledge`, in the air with nothing certain (`a = 1`);
- from the ground, a run with `$1D ≠ 0` is a jump: the counter is `air`, so that `air + 1` runs in a row have `$1D ≠ 0`, the jump among them;
- in the air `$1D ≠ 0`, and the counter goes down; from 1 he may land or not;
- a frame without his movement keeps the counter, or changes it as a frame of its kind above, but is no jump.

A start is a `HopCase`: nothing here is about one level. For the exit pipe of 1-1 (`pipeHop`: 14 runs of air, 21 pixels to the pipe's edge) 30 frames from rest, the
first of them without a push, gain at most 8736, that is 10464 less than 640 a frame. With 12 or 13 runs of air it is 10448.
-/
namespace Smb.Exec.Launch

/-- One launch check: the states it starts from with their gains, its frames, the most he may gain in them, the counter behind a jump, and the gain from which he may
leave the ground without one. -/
structure HopCase where
  st : Layer
  K : Nat
  goal : Nat
  air : Nat
  ledge : Nat

/-- The counter behind a frame that began on the ground and was no jump, `q` being the gain behind it. -/
def groundTo (ledge q : Nat) : List Nat := if ledge ≤ q then [0, 1] else [0]

/-- The counter behind a frame without his movement. -/
def idleTo (ledge q a : Nat) : List Nat := if a = 0 then groundTo ledge q else a :: airAfter a

/-- What the rest of the frame may leave behind a run of his routine to `y`, for each counter in `as`. -/
def ends (y : LX) (as : List Nat) : List (LS × Nat) :=
  (stopsOf y.v).flatMap fun w => as.map fun a => (⟨stoppedL y w, a⟩, allowL y.v)

/-- Every frame from `s` with the gain `g` so far, with what it gains. -/
def succHop (air ledge : Nat) (s : LS) (g : Nat) : List (LS × Nat) :=
  ((idleAny s.x).flatMap fun e => (idleTo ledge (g + e.2) s.a).map fun a => (⟨e.1, a⟩, e.2)) ++
    if s.a = 0 then ((groundAny s.x).flatMap fun y => ends y (groundTo ledge (g + allowL y.v))) ++ (airAny s.x).flatMap fun y => ends y [air]
    else (airAny s.x).flatMap fun y => ends y (airAfter s.a)

/-! ## The layers and their check, as in `Smb.Exec.Launch366` -/

/-- The next layer, keeping the largest gain per state and dropping what cannot beat the goal in the `left` frames after. -/
def nextHop (c : HopCase) (left : Nat) (l : Layer) : Layer := Id.run do
  let mut h : Std.HashMap LS Nat := {}
  for (s, g) in l do
    for (t, d) in succHop c.air c.ledge s g do
      let q := g + d
      if c.goal < q + 640 * left then
        match h[t]? with
        | some r => if r < q then h := h.insert t q
        | none => h := h.insert t q
  return h.toArray

/-- Layer `n` is what is left after `n` frames. -/
def layersHop (c : HopCase) : Array Layer := Id.run do
  let mut cur := c.st
  let mut out := #[cur]
  for n in [0:c.K] do
    cur := nextHop c (c.K - n - 1) cur
    out := out.push cur
  return out

def layerOkHop (c : HopCase) (left : Nat) (l next : Layer) : Bool :=
  let m := toMap next
  l.all fun e => (succHop c.air c.ledge e.1 e.2).all (stepOk c.goal left m e.2)

/-- The whole check. -/
def verifiedHop (c : HopCase) : Bool :=
  let ls := layersHop c
  decide (ls[0]! = c.st) && (List.range c.K).all (fun i => layerOkHop c (c.K - i - 1) ls[i]! ls[i+1]!) && ls[c.K]!.isEmpty

/-! ## Behind a first frame that gains little -/

/-- The states behind a first frame from `s` that gained at most `cap`, each with its greatest gain. -/
def firstsHop (air ledge cap : Nat) (s : LS) : Layer := Id.run do
  let mut h : Std.HashMap LS Nat := {}
  for (t, d) in succHop air ledge s 0 do
    let q := min d cap
    match h[t]? with
    | some r => if r < q then h := h.insert t q
    | none => h := h.insert t q
  return h.toArray

/-- Every frame from `s` leads into the start set of `c`, with its gain cut down to `cap`. -/
def firstHopIn (c : HopCase) (cap : Nat) (s : LS) : Bool :=
  (succHop c.air c.ledge s 0).all fun e => c.st.toList.any fun t => decide (t.1 = e.1) && decide (min e.2 cap ≤ t.2)

/-! ## The instance -/

/-- Behind the first frame on the exit pipe of 1-1: at most 16/256 of a pixel from pixel 2616; his feet are at 3 and 12 pixels, and the pipe is pixels 2608 to 2639, so
that he stands on it up to pixel 2636. -/
def pipeHop : HopCase := ⟨firstsHop 13 (21 * 256) 16 start, 29, 8736, 13, 21 * 256⟩

end Smb.Exec.Launch
