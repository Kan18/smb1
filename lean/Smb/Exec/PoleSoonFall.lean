import Smb.Exec.PoleSoonNinth

/-!
# How he can hold the flagpole low in the ninth and tenth movement: the search with a count of his fall

The states of `PoleSoon`, and in the block's row (mode `falls`) the number `k` of movements more that he can stay there: 2, or 3 if he is slow when he gets there. That is
`FrontOf.Brisk`. Two things of `PoleSoon.succ` are left out: a frame in which he does not move (`rests`; every frame that is not paused moves him), and his head in the pole at `$A5`
or lower (from in front of the block he does not get to pixel 3160 there, `FrontOf.Front.next`).

`fallOk R a b`: from every state at a place `q` / 16 with `a` ≤ `q` < `b`, every low grab in one of the next `R` movements is `fair`. A layer `r` is the set of states with `r` movements to go. The
layers are cut where `nearer` says that nothing can happen any more. `50448` is pixel 3153.
-/
namespace Smb.Exec.PoleSoon
open Smb.Exec.Launch
open Smb.Exec.PoleBase (Mode Way sv bools risesOn)
open Smb.Exec.PoleRight (keys keyNo)

structure FS where
  s : HS
  k : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The movements more in the block's row: into it from above, or one behind `k`. `none`: he is on the floor instead. -/
def enter (v : UInt8) : Nat := if sv v ≤ 10 then 3 else 2
def fewer (s : FS) : Option Nat :=
  match s.s.mode with
  | some .falls => if s.k = 0 then none else some (s.k - 1)
  | _ => some (enter s.s.x.v)

def landed (s : FS) (w : LX × Way) : List FS :=
  if w.2.up && !risesOn ((s.s.q + sv w.1.v) / 16) true then [] else
  if w.2.to = .falls then
    match fewer s with
    | none => []
    | some k => bools.map fun b => ⟨after s.s w b, k⟩
  else bools.map fun b => ⟨after s.s w b, 0⟩

/-- **One movement.** -/
def fallMoves (t : Tabs) (s : FS) : List FS :=
  ((over t s.s).flatMap fun p => bools.map fun b => ⟨aloft s.s p b, 0⟩) ++ (ways t s.s).flatMap (landed s)

def fallLo : Int := 50368
def fallWide : Nat := 448
def rowNo (s : FS) : Nat := match s.s.mode with
  | none => 0 | some .floor => 1 | some .f1 => 2 | some .f2 => 3 | some .s1 => 4 | some .s2 => 5 | some .falls => 6 + s.k
def fallCode (rk : Array Nat) (s : FS) : Nat := (((s.s.q - fallLo).toNat * 1680 + rk[keyNo s.s.x]!) * 10 + rowNo s) * 5 + s.s.hit
def inFall (rk : Array Nat) (h : ByteArray) (s : FS) : Bool :=
  decide (fallLo ≤ s.s.q) && decide (s.s.q < fallLo + fallWide) && decide (s.s.hit < 5) && decide (s.k < 4) && h.get! (fallCode rk s) == 1

def fallEmpty (_ : Unit) : ByteArray := Smb.Exec.PoleRight.blank (448 * 1680 * 50) (ByteArray.emptyWithCapacity (448 * 1680 * 50))
def enterSet (rk : Array Nat) (r : Nat) (a : List FS × ByteArray) (s : FS) : List FS × ByteArray :=
  let (l, h) := a
  if drop nearer r s.s || inFall rk h s then (l, h) else (s :: l, h.set! (fallCode rk s) 1)

/-- The rows he can be in, with the most that `Brisk` allows a start in the block's row. -/
def startRows (v : UInt8) : List (Option Mode × Nat) :=
  [(none, 0), (some .floor, 0), (some .falls, if sv v ≤ 12 then 3 else 2), (some .f1, 0), (some .f2, 0), (some .s1, 0), (some .s2, 0)]
def startsAt (q : Int) : List FS := keys.flatMap fun x => (startRows x.v).map fun m => ⟨⟨q, x, m.1, 4⟩, m.2⟩
def fallPlaces (a b : Int) : List Int := (List.range (b - a).toNat).map fun n : Nat => (a + n : Int)

def fallGrow (t : Tabs) (rk : Array Nat) : Nat → List FS → List ByteArray → List ByteArray
  | 0, _, a => a
  | r + 1, l, a =>
    let (next, h) := l.foldl (init := ([], fallEmpty ())) fun a s => (fallMoves t s).foldl (enterSet rk r) a
    fallGrow t rk r next (h :: a)
def fallLayers (t : Tabs) (rk : Array Nat) (R : Nat) (a b : Int) : List ByteArray :=
  let (l, h) := (fallPlaces a b).foldl (fun s q => (startsAt q).foldl (enterSet rk R) s) ([], fallEmpty ())
  fallGrow t rk R l [h]

def rows : List (Option Mode × Nat) :=
  [(none, 0), (some .floor, 0), (some .f1, 0), (some .f2, 0), (some .s1, 0), (some .s2, 0), (some .falls, 0), (some .falls, 1), (some .falls, 2), (some .falls, 3)]

/-- From `h`, `r + 1` movements to go, nothing `unfair`, and into `h'`. -/
def fallStep (t : Tabs) (rk : Array Nat) (r : Nat) (h h' : ByteArray) : Bool :=
  (fallPlaces fallLo (fallLo + fallWide)).all fun q => keys.all fun x => rows.all fun m => hits.all fun k =>
    let s : FS := ⟨⟨q, x, m.1, k⟩, m.2⟩
    !inFall rk h s || (!unfair t s.s && (fallMoves t s).all fun u => drop nearer r u.s || inFall rk h' u)

def fallOk (R : Nat) (a b : Int) : Bool :=
  let t := tabs ()
  let rk := rank ()
  let L := fallLayers t rk R a b
  (fallPlaces a b).all (fun q => (startsAt q).all fun s => drop nearer R s.s || inFall rk (L[R]!) s) && (List.range R).all fun r => fallStep t rk r (L[r + 1]!) (L[r]!)

/-- For a look at the layers. -/
def fallSizes (R : Nat) (a b : Int) : List Nat × List String :=
  let t := tabs ()
  let rk := rank ()
  let rec go : Nat → List FS → List Nat → List String → List Nat × List String
    | 0, _, n, e => (n, e)
    | r + 1, l, n, e =>
      let e := e ++ (((l.filter fun s => unfair t s.s).take 3).map fun s => s!"{r + 1}: {repr s}")
      let next := (l.foldl (init := ([], fallEmpty ())) fun a s => (fallMoves t s).foldl (enterSet rk r) a).1
      go r next (next.length :: n) e
  let l := ((fallPlaces a b).foldl (fun s q => (startsAt q).foldl (enterSet rk R) s) ([], fallEmpty ())).1
  go R l [l.length] []
end Smb.Exec.PoleSoon
