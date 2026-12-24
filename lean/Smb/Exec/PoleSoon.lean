import Smb.Exec.PoleRight

/-!
# How soon he can hold the flagpole low, from in front of it

The states of `PoleRight` with two things more: `$490`, which the collision leaves behind and which takes one direction from him in the next frame
(`hit`: its low two bits, or 4 when nothing is known), and the states higher up than `$A5` (mode `none`). `$705` and `$703` are free, as in `PoleRight`.

`layersOk T R`: from every state at a place below `$C538` / 16 = 3155.5 pixels, `R` frames to go, no path of `succ` gets to a low grab, that is to the third
frame of a slow jump with the pole in reach. A layer is the set of states with `r` frames to go. Left out of it are states that come too late (`need`) and those at a
place below `T r`, which are shown to be harmless elsewhere (`Smb.Level.Surface.PoleSoon`).
-/
namespace Smb.Exec.PoleSoon
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase
open Smb.Exec.PoleRight (cells fill keys keyNo Tab tabOf)

/-- His routine for `$490 &&& 3` = `k`. -/
def groundAt (k : UInt8) (x : LX) : List LX :=
  pads.flatMap fun sb => [0, 1].map fun t => stepL x 0 (lrOf sb) 1 (sb &&& 0xC0) t 8 sb (k &&& lrOf sb)
def airAt (k : UInt8) (x : LX) : List LX := [0, 1, 2, 3].map fun lr => stepL x 1 lr 1 0 0 8 0 (k &&& lr)
def fineGroundAt (k : UInt8) (x : LX) : List LX := (fill x).flatMap fun z => (groundAt k z).map cells
def fineAirAt (k : UInt8) (x : LX) : List LX := (fill x).flatMap fun z => (airAt k z).map cells

def bits : List UInt8 := [0, 1, 2, 3]
/-- The results by `$490 &&& 3`, and at 4 for any `$490`. -/
abbrev Tabs := Array (Tab × Tab)
def tabs (_ : Unit) : Tabs :=
  ((bits.map fun k => (tabOf (fineGroundAt k), tabOf (fineAirAt k))) ++
    [(tabOf fun x => bits.flatMap fun k => fineGroundAt k x, tabOf fun x => bits.flatMap fun k => fineAirAt k x)]).toArray
def tableOk (t : Tabs) : Bool := bits.all fun k => keys.all fun x =>
  ((fineGroundAt k x).all fun a => (t[k.toNat]!.1[keyNo x]!).contains a && (t[4]!.1[keyNo x]!).contains a) &&
    (fineAirAt k x).all fun a => (t[k.toNat]!.2[keyNo x]!).contains a && (t[4]!.2[keyNo x]!).contains a

structure HS where
  q : Int
  x : LX
  mode : Option Mode
  hit : Nat
  deriving DecidableEq, Repr, Inhabited

def fallWays (l : List LX) : List (LX × Way) :=
  l.flatMap fun p => [(p, ⟨true, true, false, .falls⟩), (p, ⟨false, true, false, .falls⟩), (p, ⟨true, false, false, .floor⟩)]

/-- His routine, where it leaves him at `$A5` or more. -/
def ways (t : Tabs) (s : HS) : List (LX × Way) :=
  match s.mode with
  | some .floor => (t[s.hit]!.1[keyNo s.x]!).map (·, ⟨true, false, false, .floor⟩) ++
      (t[s.hit]!.2[keyNo s.x]!).map (·, ⟨true, true, true, if 25 ≤ s.x.xa then .f1 else .s1⟩)
  | some .falls => fallWays (t[s.hit]!.2[keyNo s.x]!)
  | some .f1 => (t[s.hit]!.2[keyNo s.x]!).map (·, ⟨false, true, true, .f2⟩)
  | some .s1 => (t[s.hit]!.2[keyNo s.x]!).map (·, ⟨true, true, true, .s2⟩)
  | none => if beside s.q then fallWays (t[s.hit]!.2[keyNo s.x]!) else []
  | _ => []

/-- His routine, where it leaves him higher up. -/
def over (t : Tabs) (s : HS) : List LX :=
  match s.mode with
  | none => t[s.hit]!.1[keyNo s.x]! ++ t[s.hit]!.2[keyNo s.x]!
  | some .f2 | some .s2 => t[s.hit]!.2[keyNo s.x]!
  | _ => []

/-- `$490 &&& 3` behind the collision `base`. -/
def mark (px : Int) (low feet up right : Bool) : Nat :=
  if feet && !risesOn px up && 3156 ≤ px && px ≤ 3180 then (if right then 2 else 1)
  else if low && 3166 ≤ px && px ≤ 3181 then 1
  else if low && 3155 ≤ px && px ≤ 3170 then 2
  else 3

def after (s : HS) (w : LX × Way) (stop : Bool) : HS :=
  let q := s.q + sv w.1.v
  let r := dir w.1.v (w.1.md == 1)
  let o := base (q / 16) w.2.low w.2.feet w.2.up w.1.v r
  ⟨q + 16 * o.1, stoppedL w.1 (if o.2 || stop then 0 else w.1.v), some (if w.2.up && !risesOn (q / 16) true then .falls else w.2.to),
    mark (q / 16) w.2.low w.2.feet w.2.up r⟩
def aloft (s : HS) (p : LX) (stop : Bool) : HS := ⟨s.q + sv p.v, stoppedL p (if stop then 0 else p.v), none, 4⟩

def rests (s : HS) : List HS :=
  [{ s with hit := 4 }, { s with x := { s.x with v := 0 }, hit := 4 }, { s with x := stoppedL s.x 0, hit := 4 }, { s with x := stoppedL s.x s.x.v, hit := 4 }]
def succ (t : Tabs) (s : HS) : List HS :=
  rests s ++ (((over t s).flatMap fun p => bools.map (aloft s p)) ++ (ways t s).flatMap fun w => bools.map (after s w))

/-- The pixels at which one of his sides finds the middle of the pole. -/
def inReach (px : Int) : Bool := (3158 ≤ px && px ≤ 3161) || (3174 ≤ px && px ≤ 3177)
/-- One more movement is a low grab. -/
def low (t : Tabs) (s : HS) : Bool := s.mode == some .s2 && (t[s.hit]!.2[keyNo s.x]!).any fun p => inReach ((s.q + sv p.v) / 16)

/-- The frames a low grab is away at least: a slow jump off the floor takes three. -/
def need : Option Mode → Nat
  | none => 4 | some .floor => 3 | some .falls => 4 | some .f1 => 5 | some .f2 => 5 | some .s1 => 2 | some .s2 => 1
def drop (T : Nat → Int) (r : Nat) (s : HS) : Bool := decide (r < need s.mode) || decide (s.q < T r)

def optModes : List (Option Mode) := [none, some .floor, some .falls, some .f1, some .f2, some .s1, some .s2]
def modeNo : Option Mode → Nat | none => 0 | some .floor => 1 | some .falls => 2 | some .f1 => 3 | some .f2 => 4 | some .s1 => 5 | some .s2 => 6
def hits : List Nat := [0, 1, 2, 3, 4]
def rank (_ : Unit) : Array Nat := (keys.foldl (fun (a : Array Nat × Nat) k => (a.1.set! (keyNo k) a.2, a.2 + 1)) (Array.replicate 6480 0, 0)).1

def lo : Int := 50248
def wide : Nat := 560
def code (rk : Array Nat) (s : HS) : Nat := (((s.q - lo).toNat * 1680 + rk[keyNo s.x]!) * 7 + modeNo s.mode) * 5 + s.hit
def inSet (rk : Array Nat) (h : ByteArray) (s : HS) : Bool := decide (lo ≤ s.q) && decide (s.q < lo + wide) && decide (s.hit < 5) && h.get! (code rk s) == 1

def empty (_ : Unit) : ByteArray := Smb.Exec.PoleRight.blank (560 * 1680 * 35) (ByteArray.emptyWithCapacity (560 * 1680 * 35))
def visit (rk : Array Nat) (T : Nat → Int) (r : Nat) (a : List HS × ByteArray) (s : HS) : List HS × ByteArray :=
  let (l, h) := a
  if drop T r s || inSet rk h s then (l, h) else (s :: l, h.set! (code rk s) 1)

def spots : List Int := (List.range wide).map fun n : Nat => (lo + n : Int)
/-- Every state at a place below 3155.5 pixels. -/
def starts (T : Nat → Int) (R : Nat) : List HS :=
  (spots.filter fun q => T R ≤ q && q < 50488).flatMap fun q => optModes.flatMap fun m => if R < need m then [] else keys.map fun x => ⟨q, x, m, 4⟩

/-- The layers from `r` frames to go down to 0, the last one first. -/
def grow (t : Tabs) (rk : Array Nat) (T : Nat → Int) : Nat → List HS → List ByteArray → List ByteArray
  | 0, _, a => a
  | r + 1, l, a =>
    let (next, h) := l.foldl (init := ([], empty ())) fun a s => (succ t s).foldl (visit rk T r) a
    grow t rk T r next (h :: a)
def layers (t : Tabs) (rk : Array Nat) (T : Nat → Int) (R : Nat) : List ByteArray :=
  let (l, h) := (starts T R).foldl (visit rk T R) ([], empty ())
  grow t rk T R l [h]

/-- From `h`, `r + 1` frames to go, into `h'`. -/
def stepOk (t : Tabs) (rk : Array Nat) (T : Nat → Int) (r : Nat) (h h' : ByteArray) : Bool :=
  spots.all fun q => keys.all fun x => optModes.all fun m => hits.all fun k =>
    let s : HS := ⟨q, x, m, k⟩
    !inSet rk h s || (!low t s && (succ t s).all fun u => drop T r u || inSet rk h' u)

def layersOk (T : Nat → Int) (R : Nat) : Bool :=
  let t := tabs ()
  let rk := rank ()
  let L := layers t rk T R
  tableOk t && (starts T R).all (fun s => drop T R s || inSet rk (L[R]!) s) && (List.range R).all fun r => stepOk t rk T r (L[r + 1]!) (L[r]!)

/-- Places from which 40 a frame does not take him to pixel 3158. -/
def far (r : Nat) : Int := 50528 - 40 * r
/-- With 4 frames to go, everything below 3155.5 pixels is harmless (`far`'s check); before that, 40 a frame. -/
def farther (r : Nat) : Int := if r < 4 then 50528 - 40 * r else 50648 - 40 * r

end Smb.Exec.PoleSoon
